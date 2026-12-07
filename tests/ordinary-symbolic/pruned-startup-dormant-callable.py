"""An empty startup must not replace independently callable roots with PASS."""
from pathlib import Path
import subprocess
import sys
import tempfile

cli = Path(sys.argv[1]).resolve()
manifest = '''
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

def report(code, label, path=None, selection=None):
    files = "[]" if path is None else f'[{{ .path = "{path}"; .state = {selection}; }}]'
    return f'{{ .stdout = ""; .stderr = "{label}"; .code = {code}; .files = {files}; }}'

dormant = f"""
    i8(i8) dormant = fn(input) {{
        core.require(input >= 0, {report(195, "DORMANT", "leaf.json", "input")});
        input
    }};
"""
unit_dormant = f"""
    unit(i8) dormant = fn(input) {{
        core.require(input >= 0, {report(195, "DORMANT", "leaf.json", "input")});
    }};
"""
unit_relay = f"""
    unit(i8) helper = fn(input) {{
        core.require(input >= 0, {report(195, "HELPER")});
    }};
    unit(i8) dormant = fn(input) {{
        helper(input);
    }};
"""
root_prune = f"""%%start
    {dormant}
    core.narrow(false, {report(194, "FIRST-PRUNE")});
%%end"""
nested_prune = f"""%%start
    {dormant}
    unit(i8) check_startup = fn(input) {{
        core.narrow(input >= 0, {report(194, "FIRST-PRUNE", "first.json", "input")});
    }};
    check_startup(-3);
%%end"""
through_helper = f"""
    i8(i8) helper = fn(input) {{
        input
    }};
    i8(i8) dormant = fn(input) {{
        i8 answer = helper(input);
        core.require(answer >= 0, {report(195, "DORMANT", "leaf.json", "answer")});
        answer
    }};
"""

symbolic_contextual_bool = f"""%%start
    unit(bool) inspect = fn(input) {{
        bool core.context.ready = input;
        bool prior = core.context.ready;
        if (prior) {{
            bool core.context.ready = core.context.ready;
            core.context.ready = false;
            core.require(core.context.ready, {report(220, "INNER-FALSE", "inner.json", "core.context.ready")});
            core.require(prior, {report(223,"LOST-ALIAS")});
            core.context.ready = prior;
            core.require(core.context.ready, {report(224,"LOST-WRITE")});
            core.context.ready = false;
        }} else {{
            core.require(!core.context.ready, {report(222,"WRONG-PREIMAGE")});
        }};
        core.require(!core.context.ready, {report(221, "OUTER-TRUE", "outer.json", "core.context.ready")});
    }};
    %%end"""
contextual_counter = f"""%%start
    unit(u8) debit = fn(initial) {{
        core.narrow(initial == 1 || initial == 3, {report(1,"PRUNE")});
        u8 core.context.remaining = initial;
        u8 previous = core.context.remaining;
        core.context.remaining = core.context.remaining - 1;
        u8 current = core.context.remaining;
        if (current == 2) {{
            core.require(previous == 3 && initial == 3, {report(61,"LOST-PREIMAGE")});
            core.require(false, {{ .stdout = ""; .stderr = "COUNTER-DEBIT"; .code = 63; .files = [
                {{ .path = "old.json"; .state = previous; }},
                {{ .path = "new.json"; .state = core.context.remaining; }}
            ]; }});
        }} else {{
            core.require(current == 0 && previous == 1 && initial == 1, {report(59,"WRONG-DEBIT")});
        }};
    }};
    %%end"""

leaf = b'{"type":{"kind":"i8"},"value":{"kind":"range","minimum":-128,"maximum":-1}}\n'
first = b'{"type":{"kind":"i8"},"value":-3}\n'
inner = b'{"type":{"kind":"bool"},"value":false}\n'
outer = b'{"type":{"kind":"bool"},"value":true}\n'
old = b'{"type":{"kind":"u8"},"value":3}\n'
new = b'{"type":{"kind":"u8"},"value":2}\n'
def pruned(body):
    return body.replace("%%end", f'core.narrow(false, {report(194, "FIRST-PRUNE")});\n%%end')

variants = (
    (root_prune, {}, [(b"DORMANT", {"leaf.json": leaf})]),
    (nested_prune, {"first.json": first}, [(b"DORMANT", {"leaf.json": leaf})]),
    (root_prune.replace(dormant, through_helper), {}, [(b"DORMANT", {"leaf.json": leaf})]),
    (root_prune.replace(dormant, unit_dormant), {}, [(b"DORMANT", {"leaf.json": leaf})]),
    (root_prune.replace(dormant, unit_relay), {}, [(b"HELPER", {})]),
    (pruned(symbolic_contextual_bool), {}, [
        (b"INNER-FALSE", {"inner.json": inner}), (b"OUTER-TRUE", {"outer.json": outer}),
    ]),
    (pruned(contextual_counter), {}, [(b"COUNTER-DEBIT", {"old.json": old, "new.json": new})]),
)
count = 0
with tempfile.TemporaryDirectory(prefix="dev3-pruned-startup-dormant-") as path:
    root = Path(path)
    (root / "src").mkdir()
    for target in ("native", "wasm-wasip1"):
        (root / "wosy.toml").write_text(manifest.format(output=target))
        for body, before, dormant_paths in variants:
            (root / "src/main.w").write_text(body)
            for scope in ((), ("--main-flow-only",), ("--declared-package",)):
                for quota in ((), ("--max-errors", "2"), ("--all-errors",)):
                    completed = subprocess.run([cli, "check", *scope, *quota], cwd=root,
                                               capture_output=True, timeout=20)
                    selected = dormant_paths if quota == ("--all-errors",) else dormant_paths[:1]
                    if not quota or scope == ("--main-flow-only",):
                        selected = []
                    output = root / ".wosy/outputs/check"
                    expected = before.copy()
                    for _, files in selected:
                        expected.update(files)
                    observed = {p.name: p.read_bytes() for p in output.glob("*.json")}
                    assert (completed.returncode, completed.stdout, completed.stderr, observed) == (
                        194, b"", b"FIRST-PRUNE" + b"".join(label for label, _ in selected), expected
                    ), (target, scope, quota, completed, observed)
                    for generated in output.glob("*.json"):
                        generated.unlink()
                    count += 1
print(f"{count} exact pruned startup / dormant callable checks passed")
