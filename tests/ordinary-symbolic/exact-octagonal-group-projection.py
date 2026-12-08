"""Signed projection retains joint claims after two complete groups disappear."""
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


import json
guard='{.stdout="";.stderr="CUT";.code=219;.files=[];}'
mismatch='{.stdout="";.stderr="RELATION";.code=220;.files=[];}'
counter='{.stdout="";.stderr="ORDER";.code=221;.files=[{.path="a.json";.state=a;},{.path="b.json";.state=b;}];}'
cap=1<<29
with tempfile.TemporaryDirectory(prefix="dev3-octagonal-visible-sum-groups") as unique:
    n=0
    for target,ty,orientation,action in product(("native","wasm-wasip1"),("i64","i128"),("same","reverse"),("prove","witness","return")):
        root=Path(unique)/str(n)
        (root/"src").mkdir(parents=True)
        (root/"wosy.toml").write_text(manifest.format(output=target))
        bounds="".join(f"core.narrow({v}>=0,{guard});core.narrow({v}<={cap},{guard});" for v in ("x","y","h","q"))
        second="y-q" if orientation=="same" else "y+q"
        first_constraint=f"core.narrow(left<={cap},{guard});core.narrow(middle>={cap},{guard});"
        second_constraint=f"core.narrow(right>=0,{guard});" if orientation=="same" else f"core.narrow(right<={cap},{guard});"
        rel=f"a<=b" if orientation=="same" else f"total<={cap}"
        body=(f"{ty} total=a+b;" if orientation=="reverse" else "")+f"core.require({rel},{mismatch});"
        if action=="witness":
            body+=f"core.require(a<{cap//8},{counter});"
        if action=="return":
            body+=f"core.narrow(a>={cap//4},{guard});"
        function=f"unit({ty},{ty}) inspect=fn(a,b) {{{body}}};"
        sample=f"inspect({cap//4 if action=='return' else 0},{cap//4 if action=='return' else 0});"
        relation=f"inspect(x,y);"
        if action=="return":
            if orientation=="same":
                relation+=f"core.require(x>={cap//4} && y>={cap//4},{mismatch});"
            else:
                relation+=f"core.require(x>={cap//4} && y<={3*cap//4},{mismatch});"
        caller=f"unit({ty},{ty},{ty},{ty}) analyze=fn(x,y,h,q) {{{bounds}{ty} left=x+h;{ty} middle=h+q;{ty} right={second};{first_constraint}{second_constraint}{relation}}};"
        (root/"src/main.w").write_text("%%start\n"+function+sample+caller+"\n%%end")
        for scope,quota in product(((),("--main-flow-only",),("--declared-package",)),((),("--max-errors","2"),("--all-errors",))):
            out=subprocess.run([cli,"check",*scope,*quota],cwd=root,capture_output=True,timeout=20)
            wanted=action=="witness" and scope!=("--main-flow-only",)
            assert (out.returncode,out.stdout,out.stderr)==((221,b"",b"ORDER") if wanted else (0,b"",b"")),(target,ty,orientation,action,scope,quota,out)
            files=root/".wosy/outputs/check"
            shapes={item.stem:json.loads(item.read_text()) for item in files.glob("*.json")}
            if wanted:
                assert set(shapes)=={"a","b"} and all(x["type"]=={"kind":ty} for x in shapes.values()),shapes
                a,b=(shapes.get(key)["value"] for key in ("a","b"))
                assert a>=cap//8 and (a<=b if orientation=="same" else a+b<=cap),shapes
            else: assert not shapes,shapes
            for file in files.glob("*.json"): file.unlink()
            n+=1
print(f"{n} closed four-group projections agree with original bounded facts")
