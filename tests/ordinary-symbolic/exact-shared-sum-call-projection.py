"""Only the selected original input group crosses the checked call."""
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





cap=1<<34
pruned=report(233,"PRUNED")
invalid=report(234,"INVALID")
witness=report(235,"REAL").replace(".files = []",'.files = [{ .path = "p.json"; .state = p; },{ .path = "q.json"; .state = q; }]')
with tempfile.TemporaryDirectory(prefix="dev3-selected-sum-call") as directory:
    root=Path(directory); (root/"src").mkdir()
    checks=0
    for target,ty,shape in product(("native","wasm-wasip1"),("i64","u64","i128","u128"),
                                  ("receive","permuted","return","witness","grouped")):
        (root/"wosy.toml").write_text(manifest.format(output=target))
        bounds="".join(f"core.narrow({name}>=0,{pruned});core.narrow({name}<={cap},{pruned});" for name in "abcd")
        sums=f"{ty} shared=b+c; {ty} first=a+shared; {ty} second=d+shared;"
        keep=f"core.narrow(first<={cap},{pruned});core.narrow(second>={2*cap},{pruned});"
        if shape=="return": keep=f"core.narrow(first<={cap},{pruned});core.narrow(second>={cap},{pruned});"
        check=f"core.require(amount=={cap},{invalid});"
        if shape=="witness": check=f"core.require(amount<{cap},{witness});"
        if shape=="return": check=f"core.narrow(amount>={cap},{pruned});"
        if shape=="grouped":
            keep=f"core.narrow(first<={cap//2},{pruned});core.narrow(second>={cap},{pruned});"                  +f"{ty} limit=a+{cap//2};core.narrow(d<=limit,{pruned});core.narrow(a==0,{pruned});"
            check=f"core.require(amount=={cap//2},{invalid});"
        verify=f"unit({ty},{ty}) verify=fn(p,q) {{{ty} amount=p+q;{check}}};"
        real=0 if shape=="witness" else (cap//2 if shape=="grouped" else cap)
        startup=f"verify(0,{real});"
        call="verify(c,b);" if shape=="permuted" else "verify(b,c);"
        if shape=="return": call+=f"core.require(a==0 && shared=={cap},{invalid});"
        sig=",".join([ty]*4)
        body=f"unit({sig}) run=fn(a,b,c,d) {{{bounds}{sums}{keep}{call}}};"
        (root/"src/main.w").write_text("%%start\n"+verify+startup+body+"\n%%end")
        for scope,quota in product(((),("--main-flow-only",),("--declared-package",)),((),("--max-errors","2"),("--all-errors",))):
            result=subprocess.run([cli,"check",*scope,*quota],cwd=root,capture_output=True,timeout=20)
            expected=(235,b"",b"REAL") if shape=="witness" and scope!=("--main-flow-only",) else (0,b"",b"")
            assert (result.returncode,result.stdout,result.stderr)==expected,(target,ty,shape,scope,quota,result)
            location=root/".wosy/outputs/check"
            values={item.stem:json.loads(item.read_text()) for item in location.glob("*.json")}
            if expected[0]==235:
                assert set(values)=={"p","q"} and all(entry["type"]=={"kind":ty} for entry in values.values()),values
                left,right=(values[formal]["value"] for formal in ("p","q"))
                assert 0<=left<=cap and 0<=right<=cap and left+right==cap,values
            else:
                assert not values,values
            for item in location.glob("*.json"): item.unlink()
            checks+=1
print(f"{checks} calls carry the exact selected original sum group and authored outputs")
