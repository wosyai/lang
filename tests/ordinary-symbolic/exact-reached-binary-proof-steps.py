"""An authored binary step fails only at a real applicable reached leaf."""
from itertools import product
import json
from pathlib import Path
import subprocess
import sys
import tempfile
cli = Path(sys.argv[1]).resolve(strict=True)
manifest = """[package]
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


count=0
for target,(p,s,uses_step),citation,scope,limit,prior in product(
    ("native","wasm-wasip1"),((0,2,False),(4,2,True),(5,2,True),(5,9,False)),
    ("p-1,s","p,s","p-1,4"),((),("--main-flow-only",),("--declared-package",)),
    ((),("--max-errors","2"),("--all-errors",)),(False,True),
):
    prefix='core.require(false,{.stdout="PREFIX";.stderr="";.code=117;.files=[];});' if prior else ""
    text=f"""%%start
u8(u64,u8) descend=fn(p,s){{if(p>0){{descend(p-1,s)}}else{{7}}}};
proof rank for descend(p,s) -> (out)
   where(p<=4 && s<=3) ensures(out==7) decreases(p,s) {{
      if(p>0){{core.use(rank({citation}));}}else{{core.show(out==7);}}
   }}
{prefix}
u8 seen=descend({p},{s});
core.require(seen==7,{{.stdout="";.stderr="FAIL";.code=119;.files=[];}});
%%end"""
    with tempfile.TemporaryDirectory(prefix="dev3-reached-named-step-") as tmp:
        root=Path(tmp)
        (root/"src").mkdir()
        (root/"src/main.w").write_text(text)
        (root/"wosy.toml").write_text(manifest.format(output=target))
        result=subprocess.run([cli,"check",*scope,*limit],cwd=root,capture_output=True,timeout=8)
        fail=uses_step and citation!="p-1,s"
        assert (result.returncode,result.stdout)==((117,b"PREFIX") if prior else (int(fail),b"")),(target,p,s,citation,scope,limit,prior,result)
        if fail and (not prior or limit):
            assert b"proof obligation failed" in result.stderr and b"core.use" in result.stderr,result
            expectation=b"strict descent" if citation=="p,s" else b"where condition"
            assert expectation in result.stderr and b"applicable call" in result.stderr,result
            assert b"argument 1 = 4, argument 2 = 2" in result.stderr,result
            assert b"call returned" not in result.stderr,result
        else:
            assert result.stderr==b"",result
        assert not list(root.rglob("artifact-manifest.json"))
        count+=1
print(f"{count} actual proof steps keep occurrence, context and quota without inventing a return")

# The bad step is not the first applicable one.  The original function's
# return is unchanged; the first faulty proof citation is at the edge of
# the where domain, even after a quadrillion authenticated frames.
depth_cases=0
for target,scope,limit,depth in product(
    ("native","wasm-wasip1"),((),("--main-flow-only",),("--declared-package",)),
    ((),("--max-errors","2"),("--all-errors",)),(6,7,25,10**15),
):
    text=f"""%%start
u8(u64,u8) descend=fn(p,s){{if(p>0){{descend(p-1,s)}}else{{7}}}};
proof rank for descend(p,s) -> (out)
   where(p>=6 && s<=3) ensures(out==7) decreases(p,s) {{
      if(p>0){{core.use(rank(p-1,s));}}else{{core.show(out==7);}}
   }}
u8 seen=descend({depth},2);
core.require(seen==7,{{.stdout="";.stderr="FAIL";.code=119;.files=[];}});
%%end"""
    with tempfile.TemporaryDirectory(prefix="dev3-deep-reached-step-") as tmp:
        root=Path(tmp)
        (root/"src").mkdir()
        (root/"src/main.w").write_text(text)
        (root/"wosy.toml").write_text(manifest.format(output=target))
        result=subprocess.run([cli,"check",*scope,*limit],cwd=root,capture_output=True,timeout=8)
        assert (result.returncode,result.stdout)==(1,b""),(target,scope,limit,depth,result)
        assert result.stderr.count(b"proof obligation failed")==1,result
        assert b"where condition" in result.stderr and b"applicable call" in result.stderr,result
        assert b"argument 1 = 6, argument 2 = 2" in result.stderr,result
        assert b"call returned" not in result.stderr,result
        depth_cases+=1
print(f"{depth_cases} deep paths witness only their first failed citation after an authenticated prefix")
