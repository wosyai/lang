"""Branch-local additive histories and checked type limits share the original integer state."""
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




cap = 1 << 52
checks = 0
with tempfile.TemporaryDirectory(prefix="dev3-ordinary-additive-paths") as directory:
    root=Path(directory)
    (root/"src").mkdir()
    targets = ("native","wasm-wasip1")
    for target, ty, kind in product(targets, ("i64","i128","u64","u128"),
                                     ("before","after","two-way","cross-cuts","boolean","tight-type","reuse-after-join")):
        (root/"wosy.toml").write_text(manifest.format(output=target))
        bounds = report(209,"INVALID-INPUT")
        bad = report(208,"WRONG")
        fail = report(207,"AUTHORED")
        src = "".join(f"core.narrow({name} >= 0, {bounds}); core.narrow({name} <= {cap}, {bounds});"
                      for name in ("a","b"))
        bodies = {
            "before": f"if (a < b) {{ {ty} total = a+b; core.require(total >= a, {bad}); }} else {{ core.require(a >= b, {bad}); }};",
            "after": f"{ty} total = a+b; if (total > {cap}) {{ core.require(total > {cap}, {bad}); }} else {{ core.require(total <= {cap}, {bad}); }};",
            "two-way": f"{ty} total = a+b; if (total > {cap}) {{ core.require(total < {cap}, {fail}); }} else {{ core.require(total <= {cap}, {bad}); }};",
            "cross-cuts": f"{ty} total = a+b; core.narrow(total <= {cap}, {bounds}); if (a > 0) {{ core.require(b < {cap}, {bad}); }};",
            "boolean": f"{ty} total = a+b; bool acceptable = total >= b; core.require(acceptable, {bad});",
            "tight-type": f"{ty} offset = a-b; core.require(offset == 0, {bad});",
            "reuse-after-join": f"""{ty} total = a+b;
                if (a == b) {{ {ty} branch_value = a+b; core.require(branch_value == total, {bad}); }};
                {ty} original = total-b;
                core.require(original == a, {bad});""",
        }
        if kind == "tight-type":
            src = f"core.narrow(a == b, {bounds});"
        (root/"src/main.w").write_text(f"""%%start
unit({ty},{ty}) arithmetic = fn(a,b) {{
    {src}
    {bodies[kind]}
}};
%%end""")
        scopes = ((), ("--main-flow-only",), ("--declared-package",))
        quotas = ((), ("--max-errors", "2"), ("--all-errors",))
        for scope, quota in product(scopes, quotas):
            proc = subprocess.run([cli,"check",*scope,*quota],cwd=root,capture_output=True,timeout=20)
            expected = (207,b"",b"AUTHORED") if scope != ("--main-flow-only",) and kind == "two-way" else (0,b"",b"")
            assert (proc.returncode,proc.stdout,proc.stderr)==expected, (target,ty,kind,scope,quota,proc)
            assert not (root / ".wosy/artifacts").exists()
            checks += 1
print(f"{checks} exact ordinary additive control-flow checks, with typed overflow guards and real source histories")
