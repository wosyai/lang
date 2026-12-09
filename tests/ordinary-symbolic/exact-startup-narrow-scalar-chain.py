"""Exact startup returns must propagate a Narrow through a scalar chain."""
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


def output(code, label, binding=None):
    state=f'{{.path="{binding}.json";.state={binding};}}' if binding else ""
    return f'{{.stdout="";.stderr="{label}";.code={code};.files=[{state}];}}'


with tempfile.TemporaryDirectory(prefix="dev3-startup-narrow-chain") as stage:
    n=0
    for target,ty,depth,entry,refute in product(("native","wasm-wasip1"),("i8","i16","i64"),(1,3),(1,3),(False,True)):
        root=Path(stage)/str(n)
        (root/"src").mkdir(parents=True)
        (root/"wosy.toml").write_text(manifest.format(output=target))
        follow=[]
        for i in range(depth):
            prior="restrict" if not i else f"forward{i-1}"
            rule=f"core.require(result=={2 if refute else 3},{output(237,'AFTER','result')});" if i==depth-1 else ""
            follow.append(f"{ty}({ty}) forward{i} = fn(entry) {{ {ty} result={prior}(entry); {rule} result }};")
        program=f"""%%start
{ty}({ty}) restrict=fn(entry) {{ core.narrow(entry>=2,{output(236,"PRUNED","entry")}); entry }};
{" ".join(follow)}
{ty} saved=forward{depth-1}({entry});
core.require(saved=={2 if refute else 3},{output(238,"INITIALIZER")});
%%end"""
        (root/"src/main.w").write_text(program)
        for scope,quota in product(((),("--main-flow-only",),("--declared-package",)),((),("--max-errors","2"),("--all-errors",))):
            result=subprocess.run([cli,"check",*scope,*quota],cwd=root,capture_output=True,timeout=15)
            if entry==1:
                expected=(236,b"",b"PRUNED")
                state={"entry":{"type":{"kind":ty},"value":1}}
            elif refute:
                expected=(237,b"",b"AFTER"+(b"INITIALIZER" if quota else b""))
                state={"result":{"type":{"kind":ty},"value":3}}
            else:
                expected=(0,b"",b"")
                state={}
            assert (result.returncode,result.stdout,result.stderr)==expected,(target,ty,depth,entry,refute,scope,quota,result)
            dest=root/".wosy/outputs/check"
            values={f.stem:json.loads(f.read_text()) for f in dest.glob("*.json")}
            assert values==state,(values,state)
            for f in dest.glob("*.json"): f.unlink()
            n+=1
print(f"{n} startup scalar chains preserve exact surviving returns and pruned paths")
