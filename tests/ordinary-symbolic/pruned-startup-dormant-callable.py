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
leaf = b'{"type":{"kind":"i8"},"value":{"kind":"range","minimum":-128,"maximum":-1}}\n'
first = b'{"type":{"kind":"i8"},"value":-3}\n'
count = 0
with tempfile.TemporaryDirectory(prefix="dev3-pruned-startup-dormant-") as path:
    root = Path(path)
    (root / "src").mkdir()
    for target in ("native", "wasm-wasip1"):
        (root / "wosy.toml").write_text(manifest.format(output=target))
        for body, before in ((root_prune, {}), (nested_prune, {"first.json": first})):
            (root / "src/main.w").write_text(body)
            for scope in ((), ("--main-flow-only",), ("--declared-package",)):
                for quota in ((), ("--max-errors", "2"), ("--all-errors",)):
                    completed = subprocess.run([cli, "check", *scope, *quota], cwd=root,
                                               capture_output=True, timeout=20)
                    dormant_selected = bool(quota) and scope != ("--main-flow-only",)
                    output = root / ".wosy/outputs/check"
                    expected = before | ({"leaf.json": leaf} if dormant_selected else {})
                    observed = {p.name: p.read_bytes() for p in output.glob("*.json")}
                    assert (completed.returncode, completed.stdout, completed.stderr, observed) == (
                        194, b"", b"FIRST-PRUNE" + (b"DORMANT" if dormant_selected else b""), expected
                    ), (target, scope, quota, completed, observed)
                    for generated in output.glob("*.json"):
                        generated.unlink()
                    count += 1
print(f"{count} exact pruned startup / dormant callable checks passed")
