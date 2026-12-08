"""A third comparison uses the same signed original input groups."""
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





cap=1<<39
pruned=report(224,"PRUNED")
invalid=report(225,"INVALID")
names=("a","b","c","d","first","second")
files=",".join(f'{{ .path = "{name}.json"; .state = {name}; }}' for name in names)
real=report(226,"REAL").replace(".files = []",f".files = [{files}]")
with tempfile.TemporaryDirectory(prefix="dev3-grouped-order-sums") as directory:
    root=Path(directory)
    (root/"src").mkdir()
    cases=0
    for target,ty,shape in product(("native","wasm-wasip1"),("i64","u64","i128","u128"),
                                  ("derive","strict","branches","witness","cut","reflected")):
        (root/"wosy.toml").write_text(manifest.format(output=target))
        initial="".join(f"core.narrow({x}>=0,{pruned});core.narrow({x}<={cap},{pruned});" for x in "abcd")
        source=f"{ty} shared=b+c; {ty} first=a+shared; {ty} second=d+shared;"
        low=f"core.narrow(first<={cap},{pruned});"
        high=f"core.narrow(second>={cap},{pruned});"
        demand=f"core.require(d>=a,{invalid});"
        if shape=="strict":
            low=f"core.narrow(first<{cap},{pruned});"
            demand=f"core.require(d>a,{invalid});"
        if shape=="branches":
            demand=f"if (d<a) {{core.require(false,{invalid});}} else {{core.require(d>=a,{invalid});}};"
        if shape=="witness":
            demand+=f"core.require(d<=a,{real});"
        if shape=="cut":
            demand=f"core.narrow(a<d,{pruned}); core.require(d>a,{invalid});core.require(a<{cap},{invalid});"
        if shape=="reflected":
            if ty.startswith("u"): continue
            source=f"{ty} shared=b+c;{ty} first=a+shared;{ty} second=d-shared;"
            low=f"core.narrow(first>={cap},{pruned});"
            high=f"core.narrow(second>=0,{pruned});"
            demand=f"{ty} total=a+d;core.require(total>={cap},{invalid});"
        bind=",".join([ty]*4)
        para=f"unit({bind}) verify=fn(a,b,c,d) {{{initial}{source}{low}{high}{demand}}};"
        (root/"src"/"main.w").write_text("%%start\n"+para+"\n%%end")
        for scope,quota in product(((),("--main-flow-only",),("--declared-package",)),
                                  ((),("--max-errors","2"),("--all-errors",))):
            result=subprocess.run([cli,"check",*scope,*quota],cwd=root,capture_output=True,timeout=15)
            expected=(226,b"",b"REAL") if shape=="witness" and scope!=("--main-flow-only",) else (0,b"",b"")
            assert (result.returncode,result.stdout,result.stderr)==expected,(target,ty,shape,scope,quota,result)
            location=root/".wosy/outputs/check"
            seen={item.stem:json.loads(item.read_text()) for item in location.glob("*.json")}
            if expected[0]==226:
                assert set(seen)==set(names) and all(item["type"]=={"kind":ty} for item in seen.values()),seen
                a,b,c,d,lo,hi=(seen[name]["value"] for name in names)
                assert 0<=a<d<=cap and 0<=b<=cap and 0<=c<=cap,seen
                assert lo==a+b+c<=cap<=hi==b+c+d,seen
            else:
                assert not seen,seen
            for item in location.glob("*.json"): item.unlink()
            cases+=1
print(f"{cases} grouped signed-order Check cases keep original jointly possible inputs")
