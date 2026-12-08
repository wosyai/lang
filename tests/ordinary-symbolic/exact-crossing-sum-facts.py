"""Crossing sum constraints retain their shared original terms."""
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




cap=1<<38
pruned=report(215,"PRUNED")
invalid=report(216,"INVALID")
names=("a","b","c","d","first","second")
files=",".join(f'{{ .path = "{name}.json"; .state = {name}; }}' for name in names)
real=report(217,"REAL").replace(".files = []",f".files = [{files}]")
with tempfile.TemporaryDirectory(prefix="dev3-crossing-sums") as work:
    root=Path(work)
    (root/"src").mkdir()
    cases=0
    for target,ty in product(("native","wasm-wasip1"),("i64","u64","i128","u128")):
        (root/"wosy.toml").write_text(manifest.format(output=target))
        initial="".join(f"core.narrow({x}>=0,{pruned});core.narrow({x}<={cap},{pruned});" for x in "abcd")
        def narrowed(expression): return f"core.narrow({expression},{pruned});"
        def required(expression,result=invalid): return f"core.require({expression},{result});"
        plain=f"{ty} shared=b+c; {ty} first=a+shared; {ty} second=d+shared;"
        expected=required(f"a==0 && d=={cap}")+required(f"first=={cap} && second=={2*cap}")
        first=narrowed(f"first<={cap}")
        second=narrowed(f"second>={2*cap}")
        test={
            "forward":plain+first+second+expected,
            "reverse":plain+second+first+expected,
            "impossible":plain+first+narrowed(f"second>{2*cap}"),
            "witness":plain+first+second+required(f"b=={cap}",real)+expected,
        }
        if ty.startswith("i"):
            test["reflected"]=f"{ty} shared=b+c; {ty} first=a+shared; {ty} second=d-shared;"                 +narrowed(f"first>={2*cap}")+narrowed("second>=0")+required(f"a=={cap} && d=={cap}")                 +required(f"first=={2*cap} && second==0")
        for shape,body in test.items():
            signature=",".join([ty]*4)
            (root/"src/main.w").write_text(f"%%start\nunit({signature}) proof=fn(a,b,c,d) {{{initial}{body}}};\n%%end")
            scopes=((),("--main-flow-only",),("--declared-package",))
            quotas=((),("--max-errors","2"),("--all-errors",))
            for scope,quota in product(scopes,quotas):
                result=subprocess.run([cli,"check",*scope,*quota],cwd=root,capture_output=True,timeout=20)
                expected=(0,b"",b"")
                if scope!=("--main-flow-only",):
                    if shape=="impossible": expected=(215,b"",b"PRUNED")
                    if shape=="witness": expected=(217,b"",b"REAL")
                assert (result.returncode,result.stdout,result.stderr)==expected,(target,ty,shape,scope,quota,result)
                location=root/".wosy/outputs/check"
                observed={item.stem:json.loads(item.read_text()) for item in location.glob("*.json")}
                if expected[0]==217:
                    assert set(observed)==set(names),observed
                    assert all(item["type"]=={"kind":ty} for item in observed.values()),observed
                    a,b,c,d,lo,hi=(observed[name]["value"] for name in names)
                    assert a==0 and d==cap and 0<=b<cap and 0<=c<=cap and b+c==cap,observed
                    assert lo==a+b+c==cap and hi==b+c+d==2*cap,observed
                else:
                    assert not observed,observed
                for item in location.glob("*.json"): item.unlink()
                cases+=1
print(f"{cases} original-input crossing sums and authored outcomes agree")
