"""Verify contextual Boolean writes, shadowing and first-versus-all diagnostic output."""
from pathlib import Path
import subprocess, sys, tempfile
cli=Path(sys.argv[1]).resolve()
manifest='''
[package]
name = "app"
default_target = "app"
source_root = "src"
[comments]
categories = []
[builders]
[runners]
[targets.app]
root = "src/main.w"
[targets.app.artifacts.main]
artifact = "RuntimeStdio"
[targets.app.artifacts.main.profiles.dev]
backend = "llvm"
output = "{output}"
builder = "never"
run_runner = "never"
[targets.app.profiles.dev]
main_artifact = "main"
'''
def report(code,label):
    return '{ .stdout = ""; .stderr = "'+label+'"; .code = '+str(code)+'; .files = []; }'
def state_report(code, label, selected, extra=""):
    return ('{ .stdout = ""; .stderr = "'+label+'"; .code = '+str(code)
            +'; .files = [{ .path = "state.json"; .state = '+selected+'; }'+extra+']; }')
contextual_bool_scopes = f"""%%start
    unit() startup = fn {{
        bool initial = true;
        bool core.context.ready = initial;
        if (core.context.ready) {{
            bool core.context.ready = core.context.ready;
            core.context.ready = false;
            core.require(core.context.ready, {state_report(220,"INNER-FALSE","core.context.ready").replace("state.json","inner.json")});
        }};
        core.require(!core.context.ready, {state_report(221,"OUTER-TRUE","core.context.ready").replace("state.json","outer.json")});
    }};
    startup();
    %%end"""
symbolic_contextual_bool = f"""%%start
    unit(bool) inspect = fn(input) {{
        bool core.context.ready = input;
        bool prior = core.context.ready;
        if (prior) {{
            bool core.context.ready = core.context.ready;
            core.context.ready = false;
            core.require(core.context.ready, {state_report(220,"INNER-FALSE","core.context.ready").replace("state.json","inner.json")});
            core.require(prior, {report(223,"LOST-ALIAS")});
            core.context.ready = prior;
            core.require(core.context.ready, {report(224,"LOST-WRITE")});
            core.context.ready = false;
        }} else {{
            core.require(!core.context.ready, {report(222,"WRONG-PREIMAGE")});
        }};
        core.require(!core.context.ready, {state_report(221,"OUTER-TRUE","core.context.ready").replace("state.json","outer.json")});
    }};
    %%end"""
cases = [
    ("exact-startup-contextual-bool-restores-outer",contextual_bool_scopes,220,b"INNER-FALSEOUTER-TRUE"),
    ("symbolic-contextual-bool-restores-outer",symbolic_contextual_bool,220,b"INNER-FALSEOUTER-TRUE"),
    ("exact-startup-contextual-bool-restores-symbolic-shape",symbolic_contextual_bool.replace(
        "%%end","inspect(false); inspect(true); %%end"),220,b"INNER-FALSEOUTER-TRUE"),
]

cases.append(("symbolic-contextual-bool-no-failure", f"""%%start
    unit(bool) inspect = fn(input) {{
        bool core.context.ready = input;
        if (core.context.ready) {{
            bool core.context.ready = core.context.ready;
            core.context.ready = false;
            core.require(!core.context.ready, {report(221,"INNER")});
        }};
        if (input) {{
            core.require(core.context.ready, {report(222,"OUTER-TRUE")});
        }} else {{
            core.require(!core.context.ready, {report(223,"OUTER-FALSE")});
        }};
    }};
    %%end""", 0, b""))
inner = {"inner.json": b'{"type":{"kind":"bool"},"value":false}\n'}
outer = {"outer.json": b'{"type":{"kind":"bool"},"value":true}\n'}
count = 0
with tempfile.TemporaryDirectory(prefix="dev3-exact-bool-context-") as work:
    root = Path(work)
    (root / "src").mkdir()
    for target in ("native", "wasm-wasip1"):
        (root / "wosy.toml").write_text(manifest.format(output=target))
        for name, code, status, both in cases:
            (root / "src" / "main.w").write_text(code)
            for scope in ("--main-flow-only", "--declared-package"):
                for all_errors in (False, True):
                    flags = [scope]
                    if all_errors:
                        flags.append("--all-errors")
                    result = subprocess.run([cli, "check", *flags], cwd=root,
                                            capture_output=True, timeout=30)
                    uncalled = name.startswith("symbolic") and scope == "--main-flow-only"
                    expectation = (0, b"", {}) if uncalled or status == 0 else (
                        status, both if all_errors else b"INNER-FALSE",
                        inner | outer if all_errors else inner)
                    output = root / ".wosy" / "outputs" / "check"
                    found = {p.name: p.read_bytes() for p in output.glob("*.json")}
                    assert not result.stdout and (result.returncode, result.stderr, found) == expectation, (
                        target, name, flags, expectation, result, found)
                    for path in output.glob("*.json"):
                        path.unlink()
                    count += 1
print(f"{count} exact contextual Boolean checks passed")
