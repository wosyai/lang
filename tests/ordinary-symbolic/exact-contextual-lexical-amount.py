"""The evaluated contextual write retains dependencies of its symbolic operand."""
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
outside='{.stdout="";.stderr="PRUNE";.code=208;.files=[];}'
broken='{.stdout="";.stderr="BROKEN";.code=209;.files=[];}'
witness='{.stdout="";.stderr="SMALL";.code=210;.files=[{.path="a.json";.state=a;},{.path="b.json";.state=b;},{.path="c.json";.state=c;},{.path="before.json";.state=before;},{.path="after.json";.state=after;}];}'
with tempfile.TemporaryDirectory(prefix="dev3-contextual-lexical-amount") as unique:
    tests=0
    for target,ty,reached,operation,need_witness in product(("native","wasm-wasip1"),("i64","u64"),(False,True),("+","-"),(False,True)):
        root=Path(unique)/str(tests)
        (root/"src").mkdir(parents=True)
        (root/"wosy.toml").write_text(manifest.format(output=target))
        guards="".join(f"core.narrow({v}>=0,{outside});core.narrow({v}<=12,{outside});" for v in "abc")
        initial=f"{ty} sum=a+(b+c);{ty} core.context.balance=sum;{ty} before=core.context.balance;"
        update=f"core.context.balance=core.context.balance{operation}b;{ty} after=core.context.balance;"
        recompute=f"{ty} derived=a+c;"
        if operation=="+":
            recompute=f"{ty} offset=b+b;{ty} derived=a+(offset+c);"
        relation=f"core.require(after==derived,{broken});core.require(before==sum,{broken});"
        if need_witness: relation+=f"core.require(after>=10,{witness});"
        main=f"unit({ty},{ty},{ty}) audit=fn(a,b,c) {{{guards}{initial}{update}{recompute}{relation}}};"
        if reached: main+="audit(1,2,3);"
        (root/"src/main.w").write_text("%%start\n"+main+"\n%%end")
        for scope,quota in product(((),("--main-flow-only",),("--declared-package",)),((),("--max-errors","2"),("--all-errors",))):
            result=subprocess.run([cli,"check",*scope,*quota],cwd=root,capture_output=True,timeout=20)
            rejected=need_witness and (reached or scope!=("--main-flow-only",))
            assert (result.returncode,result.stdout,result.stderr)==((210,b"",b"SMALL") if rejected else (0,b"",b"")),(target,ty,reached,operation,scope,quota,result)
            outputs=root/".wosy/outputs/check"
            state={item.stem:json.loads(item.read_text()) for item in outputs.glob("*.json")}
            if rejected:
                assert set(state)=={"a","b","c","before","after"} and all(item["type"]=={"kind":ty} for item in state.values()),state
                a,b,c,before,after=(state[key]["value"] for key in ("a","b","c","before","after"))
                if reached:
                    assert (a,b,c,before,after)==(1,2,3,6,8 if operation=="+" else 4),state
                if all(isinstance(n,int) for n in (a,b,c,before,after)):
                    assert before==a+b+c and after==before+(b if operation=="+" else -b) and 0<=after<10,state
            else: assert not state,state
            for item in outputs.glob("*.json"): item.unlink()
            tests+=1
print(f"{tests} authored proofs of contextual writes retain the original checked argument")
