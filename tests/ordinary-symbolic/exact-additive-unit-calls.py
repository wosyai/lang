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
with tempfile.TemporaryDirectory(prefix="dev3-additive-call-continuations") as directory:
    root = Path(directory)
    (root/"src").mkdir()
    (root/"wosy.toml").write_text(manifest.format(output="native"))
    invalid = report(201,"IMPOSSIBLE")
    positive = report(202,"POSITIVE")
    agreement = report(203,"RESTRICTION")
    pruned = report(204,"PRUNED")

    checks = 0
    shapes = ("actual-pass","actual-fail","symbolic-pass","symbolic-after","symbolic-cross","symbolic-nested",
              "different-order", "real-counterexample")
    for target, ty, kind, case in product(("native","wasm-wasip1"), ("i64","u64"), ("local","import"), shapes):
        (root/"wosy.toml").write_text(manifest.format(output=target))
        text = f"""%%start
unit({ty},{ty}) arithmetic = fn(a,b) {{
    core.narrow(a >= 0, {pruned}); core.narrow(a <= {cap}, {pruned});
    core.narrow(b >= 0, {pruned}); core.narrow(b <= {cap}, {pruned});
    {ty} total = a+b;
    core.require(total >= a, {invalid});
    core.narrow(total < {cap}, {pruned});
}};
"""

        if kind == "import":
            (root/"src/statistics.w").write_text(text+"%%end")
            text = '%%start\nstats = namespace app "statistics.w";\n'
        cases = {
            "actual-pass": "arithmetic(20,30);",
            "actual-fail": f"arithmetic({cap-1},2);",
            "symbolic-pass": f"unit({ty},{ty}) consumer = fn(a,b) {{ arithmetic(a,b); }};",
            "symbolic-after": f"unit({ty},{ty}) consumer = fn(a,b) {{ arithmetic(a,b); core.require(a < {cap}, {invalid}); }};",
            "symbolic-cross": f"unit({ty},{ty}) consumer = fn(a,b) {{ arithmetic(a,b); {ty} next = a + b; core.require(next < {cap}, {invalid}); }};",
            "symbolic-nested": f"""unit({ty},{ty}) relay = fn(u,v) {{ arithmetic(u,v); }};
                 unit({ty},{ty}) consumer = fn(a,b) {{ relay(a,b); core.require(a < {cap}, {invalid}); }};""",
            "different-order": f"unit({ty},{ty}) consumer = fn(a,b) {{ arithmetic(b,a); {ty} total = a+b; core.require(total < {cap},{invalid}); }};",
            "real-counterexample": f"unit({ty},{ty}) consumer = fn(a,b) {{ arithmetic(a,b); core.require(a == b,{positive}); }};",
        }
        code = cases[case]
        if kind == "import": code = code.replace("arithmetic(", "stats.arithmetic(")
        (root/"src/main.w").write_text(text + code + "\n%%end")
        scopes = ((), ("--main-flow-only",), ("--declared-package",))
        quotas = ((), ("--max-errors","2"), ("--all-errors",))
        for scope, quota in product(scopes, quotas):
            proc = subprocess.run([cli,"check",*scope,*quota],cwd=root,capture_output=True,timeout=20)
            expected = (0,b"",b"")
            if case == "actual-fail": expected = (204,b"",b"PRUNED")
            if case == "real-counterexample" and scope != ("--main-flow-only",):
                # A false equality occupies one structural history.
                expected = (202,b"",b"POSITIVE")
            assert (proc.returncode,proc.stdout,proc.stderr)==expected,(target,ty,kind,case,scope,quota,proc)
            checks += 1
print(f"{checks} exact typed Unit call checks preserve the original relation and check scope")
