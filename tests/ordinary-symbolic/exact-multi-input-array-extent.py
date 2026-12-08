"""Observe the checked construction-time extent of independent dynamic arrays."""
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





outside=report(236,"OUTSIDE")
lost=report(237,"DETACHED")
names=("a","b","c","observed")
files=",".join(f'{{ .path = "{name}.json"; .state = {name}; }}' for name in names)
density=report(238,"DENSITY").replace(".files = []",f".files = [{files}]")
with tempfile.TemporaryDirectory(prefix="dev3-multi-input-extent") as directory:
    root=Path(directory); (root/"src").mkdir()
    tested=0
    for target,reached,shape in product(("native","wasm-wasip1"),(False,True),
                                        ("named","inline","two-arrays","index-proof","authored-counterexample")):
        (root/"wosy.toml").write_text(manifest.format(output=target))
        limits="".join(f"core.narrow({v}<=32,{outside});" for v in "abc")
        if shape=="index-proof":
            limits+=f"core.narrow(c>=1,{outside});"
        summed=f"u64 partial=b+c;u64 expected=a+partial;core.narrow(expected>=2,{outside});core.narrow(expected<=32,{outside});"
        source="a+(b+c)" if shape in ("inline","two-arrays","index-proof") else "expected"
        body=f"{limits}{summed}i8[{source}] sea;u64 observed=core.array_len(&sea);core.require(observed==expected,{lost});"
        if shape=="two-arrays":
            body+=f"i8[a+(b+c)+1] orbit;u64 second=core.array_len(&orbit);core.require(second>observed,{lost});"
        if shape=="index-proof":
            body+=f"u64 position=a+b;core.require(position<observed,{lost});"
        if shape=="authored-counterexample":
            body+=f"core.require(observed>=8,{density});"
        main=f"unit(u64,u64,u64) verify=fn(a,b,c) {{{body}}};"
        if reached: main+="verify(1,1,1);"
        (root/"src/main.w").write_text("%%start\n"+main+"\n%%end")
        for scope,quota in product(((),("--main-flow-only",),("--declared-package",)),
                                  ((),("--max-errors","2"),("--all-errors",))):
            result=subprocess.run([cli,"check",*scope,*quota],cwd=root,capture_output=True,timeout=20)
            expected=(238,b"",b"DENSITY") if shape=="authored-counterexample" and (reached or scope!=("--main-flow-only",)) else (0,b"",b"")
            assert (result.returncode,result.stdout,result.stderr)==expected,(target,reached,shape,scope,quota,result)
            out=root/".wosy/outputs/check"
            seen={item.stem:json.loads(item.read_text()) for item in out.glob("*.json")}
            if expected[0]==238:
                assert set(seen)==set(names) and all(data["type"]=={"kind":"u64"} for data in seen.values()),seen
                a,b,c,observed=(seen[name]["value"] for name in names)
                assert observed==a+b+c and 2<=observed<8,seen
                if reached: assert (a,b,c,observed)==(1,1,1,3),seen
            else: assert not seen,seen
            for item in out.glob("*.json"):item.unlink()
            tested+=1
print(f"{tested} checked extent histories preserve original arithmetic and allocation identity")
