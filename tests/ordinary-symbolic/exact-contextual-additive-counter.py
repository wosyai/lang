"""Preserve a scoped mathematical counter's typed values before and after an update."""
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





outside=report(245,"OUTSIDE")
invalid=report(246,"LOST")
names=("a","b","c","old","now")
filelist=",".join(f'{{ .path = "{name}.json"; .state = {name}; }}' for name in names)
counter=report(247,"COUNTER").replace(".files = []",f".files = [{filelist}]")
with tempfile.TemporaryDirectory(prefix="dev3-original-context-counters") as directory:
    checks=0
    for target,ty,reached,delta,need_witness,origin in product(("native","wasm-wasip1"),("u64","i64"),
                (False,True),(1,2),(False,True),("sum","plain")):
        root=Path(directory)/str(checks); (root/"src").mkdir(parents=True)
        (root/"wosy.toml").write_text(manifest.format(output=target))
        bounds="".join(f"core.narrow({x}>=0,{outside});core.narrow({x}<=32,{outside});" for x in "abc")
        sums=f"{ty} partial=b+c;{ty} old_expected=a+partial;" if origin=="sum" else f"{ty} old_expected=a;"
        require_before=f"core.narrow(old_expected>={delta},{outside});core.narrow(old_expected<=32,{outside});"
        change=f"{ty} core.context.remaining=old_expected;{ty} old=core.context.remaining;"
        change+=f"core.context.remaining=core.context.remaining-{delta};{ty} now=core.context.remaining;{ty} new_expected=old_expected-{delta};"
        verdict=f"core.require(old==old_expected,{invalid});core.require(now==new_expected,{invalid});"
        if need_witness: verdict+=f"core.require(now>=8,{counter});"
        core=f"unit({ty},{ty},{ty}) verify=fn(a,b,c) {{{bounds}{sums}{require_before}{change}{verdict}}};"
        if reached: core+="verify(3,2,1);"
        (root/"src/main.w").write_text("%%start\n"+core+"\n%%end")
        for scope,quota in product(((),("--main-flow-only",),("--declared-package",)),
                                  ((),("--max-errors","2"),("--all-errors",))):
            result=subprocess.run([cli,"check",*scope,*quota],cwd=root,capture_output=True,timeout=18)
            expected=(247,b"",b"COUNTER") if need_witness and (reached or scope!=("--main-flow-only",)) else (0,b"",b"")
            assert (result.returncode,result.stdout,result.stderr)==expected,(target,ty,reached,delta,need_witness,origin,scope,quota,result)
            out=root/".wosy/outputs/check"
            values={item.stem:json.loads(item.read_text()) for item in out.glob("*.json")}
            if expected[0]==247:
                assert set(values)==set(names) and all(x["type"]=={"kind":ty} for x in values.values()),values
                a,b,c,old,now=(values[key]["value"] for key in names)
                limits=lambda value: (value,value) if isinstance(value,int) else (value["minimum"],value["maximum"])
                assert all(0<=lo<=hi<=32 for lo,hi in map(limits,(a,b,c,old,now))),values
                assert limits(now)==tuple(x-delta for x in limits(old)) and limits(now)[1]<8,values
                if origin=="sum" and all(isinstance(n,int) for n in (a,b,c,old)):
                    assert old==a+b+c,values
                if origin=="plain":
                    assert limits(a)==limits(old),values
                    if not reached:
                        assert limits(b)==limits(c)==(0,32),values
                if reached:
                    given=6 if origin=="sum" else 3
                    assert (a,b,c,old,now)==(3,2,1,given,given-delta),values
            else: assert not values,values
            for item in out.glob("*.json"): item.unlink()
            checks+=1
print(f"{checks} scoped counter proofs retain the exact original input and old contextual value")
