"""Exact symbolic sums retain their original typed operands and authored output."""
from itertools import product
import json
from pathlib import Path
import subprocess
import sys
import tempfile

cli = Path(sys.argv[1]).resolve(strict=True)
manifest = """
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
"""


def report(code, label):
    return f'{{ .stdout = ""; .stderr = "{label}"; .code = {code}; .files = []; }}'



cap = 1 << 40
with tempfile.TemporaryDirectory(prefix="dev3-full-width-sums") as directory:
    root=Path(directory)
    (root / "src").mkdir()
    checks = 0
    targets = ("native", "wasm-wasip1")
    types = ("i64", "i128", "u64", "u128")
    shapes = ("interval", "cancel", "monotone", "nested", "absorption", "narrow", "infeasible", "files", "parity", "scaled-cap")
    for target, ty, shape in product(targets, types, shapes):
        reject = report(220, "UNEXPECTED")
        narrowed = report(221,"PRUNED")
        after = report(223,"NEXT")
        names = ("a", "b", "total")
        file_items = ",".join(f'{{ .path = "{name}.json"; .state = {name}; }}' for name in names)
        report_selected = report(222,"SUM").replace('.files = []',f'.files = [{file_items}]')
        program = {
            "interval": f"core.require(total <= {2*cap}, {reject});",
            "cancel": f"{ty} recovered = total - a; core.require(recovered == b, {reject});",
            "monotone": f"core.require(total >= a && total >= b, {reject});",
            "nested": f"{ty} bridge = total - a; {ty} rebuilt = a + bridge; core.require(rebuilt == total, {reject});",
            "absorption": f"{ty} bridge = total - a; core.require(bridge == b && total >= a, {reject});",
            "narrow": f"core.narrow(total <= {cap}, {narrowed}); core.require(total <= {cap}, {reject});",
            "infeasible": f"core.narrow(total > {2*cap}, {narrowed}); core.require(false, {reject});",
            "parity": f"{ty} scaled = total * 2; core.require(scaled != {2*cap - 1}, {reject});",
            "scaled-cap": f"{ty} scaled = 2 * total; core.narrow(scaled < {2*cap - 1}, {narrowed}); core.require(total <= {cap - 1}, {reject});",
            "files": f"core.require(total <= {2*cap - 1}, {report_selected}); core.require(total < {2*cap}, {after});",
        }[shape]
        bounds = "".join(f"core.narrow({name} >= 0, {reject}); core.narrow({name} <= {cap}, {reject});"
                         for name in ('a','b'))
        (root / "wosy.toml").write_text(manifest.format(output=target))
        (root / "src/main.w").write_text(f"""%%start
unit({ty},{ty}) inspect = fn(a,b) {{
    {bounds}
    {ty} total = a + b;
    {program}
}};
%%end""")
        scopes = ((), ("--main-flow-only",), ("--declared-package",))
        quotas = ((), ("--max-errors", "2"), ("--all-errors",))
        for scope, quota in product(scopes, quotas):
            result = subprocess.run([cli, "check", *scope, *quota], cwd=root, capture_output=True, timeout=20)
            expected = (0, b"", b"")
            active = scope != ("--main-flow-only",)
            if active and shape == "files": expected = (222,b"",b"SUM"+(b"NEXT" if quota else b""))
            if active and shape == "infeasible": expected = (221,b"",b"PRUNED")
            assert (result.returncode,result.stdout,result.stderr) == expected, (target,ty,shape,scope,quota,result)
            outputs = root / ".wosy/outputs/check"
            files = {file.stem: json.loads(file.read_text()) for file in outputs.glob("*.json")}
            if active and shape == "files":
                assert files == {
                    name: {"type":{"kind":ty},"value":2*cap if name == "total" else cap} for name in names
                }, files
            else:
                assert not files, files
            for file in outputs.glob("*.json"): file.unlink()
            checks += 1
print(f"{checks} exact ordinary signed/unsigned addition and subtraction checks on both backend targets")
