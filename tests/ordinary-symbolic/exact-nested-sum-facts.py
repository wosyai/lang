"""Exact nested sums retain component relations and feasible call continuations."""
from itertools import product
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




cap = 1 << 39
pruned = report(218,"PRUNED")
invalid = report(219,"IMPOSSIBLE")
with tempfile.TemporaryDirectory(prefix="dev3-nested-sum") as directory:
    root = Path(directory)
    (root/"src").mkdir()
    cases = 0
    for target, ty in product(("native","wasm-wasip1"), ("i64","u64","i128","u128")):
        (root/"wosy.toml").write_text(manifest.format(output=target))
        narrow = lambda x: f"core.narrow({x} >= 0,{pruned}); core.narrow({x} <= {2*cap},{pruned});"
        def require(expression):
            return f"core.require({expression},{invalid});"
        def cut(expression):
            return f"core.narrow({expression},{pruned});"
        bounds = " ".join(narrow(x) for x in "abc")
        sums = f"{ty} partial=b+c; {ty} total=a+partial;"
        shapes = {
            "forward": sums+cut(f"total<={cap}")+cut(f"partial>={cap}")+require(f"a==0 && partial=={cap}"),
            "reverse": sums+cut(f"partial>={cap}")+cut(f"total<={cap}")+require(f"a==0 && partial=={cap}"),
            "impossible": sums+cut(f"total<={cap}")+cut(f"partial>{cap}"),
            "callee": sums+cut(f"total<={cap}")+cut("a>=1")+"used(b,c);",
            "returned": sums+cut(f"total<={cap}")+"used(b,c);"+require(f"a==0 && partial=={cap}"),
            "siblings": narrow("d")+f"{ty} left=a+b; {ty} right=c+d; {ty} total=left+right;"
                +cut(f"total<={cap}")+cut(f"left>={cap//2}")+cut(f"right>={cap//2}")
                +require(f"left=={cap//2} && right=={cap//2}"),
        }
        if ty.startswith("i"):
            shapes["reflected"] = f"{ty} partial=b+c; {ty} total=a-partial;"+cut("total<=0")+cut(f"partial<={cap}")+require(f"a<={cap}")
        for shape, body in shapes.items():
            header = ""
            if shape in ("callee", "returned"):
                action = require(f"partial<{cap}") if shape=="callee" else cut(f"partial>={cap}")
                header = f"unit({ty},{ty}) used=fn(p,q) {{{narrow('p')}{narrow('q')}{ty} partial=p+q;{action}}};"
                header += "used(3,2);" if shape=="callee" else f"used({cap},0);"
            inputs = "a,b,c,d" if shape=="siblings" else "a,b,c"
            signature = ",".join([ty]*len(inputs.split(",")))
            decl = f"unit({signature}) worker=fn({inputs}) {{{bounds}{body}}};"
            (root/"src/main.w").write_text("%%start\n"+header+decl+"\n%%end")
            scopes = ((), ("--main-flow-only",), ("--declared-package",))
            quotas = ((), ("--max-errors","2"), ("--all-errors",))
            for scope, quota in product(scopes, quotas):
                result = subprocess.run([cli,"check",*scope,*quota],cwd=root,capture_output=True,timeout=20)
                expected = (0,b"",b"")
                if shape=="impossible" and scope != ("--main-flow-only",):
                    expected = (218,b"",b"PRUNED")
                assert (result.returncode,result.stdout,result.stderr)==expected,(target,ty,shape,scope,quota,result)
                cases += 1
print(f"{cases} nested typed sums, selected calls, and scoped Check reports agree")
