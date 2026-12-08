"""Wide counter domains retain exact old/current values without enumeration."""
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


with tempfile.TemporaryDirectory(prefix="dev3-context-counter-interval") as stage:
    n=0
    for target,ty,bound,delta,refute in product(("native","wasm-wasip1"),("u64","i64"),
            (64,25000,1000000),(1,3),(False,True)):
        root=Path(stage)/str(n)
        (root/"src").mkdir(parents=True)
        (root/"wosy.toml").write_text(manifest.format(output=target))
        previous=2 if refute else 1
        program=f"""%%start
unit({ty}) update=fn(initial) {{
    core.narrow(initial>=0, {{.stdout="";.stderr="LOW";.code=244;.files=[];}});
    core.narrow(initial<={bound}, {{.stdout="";.stderr="HIGH";.code=244;.files=[];}});
    {ty} core.context.remaining=initial;
    {ty} previous=core.context.remaining;
    core.context.remaining=core.context.remaining+{delta};
    {ty} reading=core.context.remaining;
    if(reading=={1+delta}) {{
        core.require(previous=={previous} && initial=={previous}, {{.stdout="";.stderr="WIDE";.code=245;
            .files=[{{.path="before.json";.state=previous;}},{{.path="after.json";.state=core.context.remaining;}}];}});
    }} else {{
        core.require(reading!={1+delta},{{.stdout="";.stderr="OTHER";.code=246;.files=[];}});
    }};
}};
%%end"""
        (root/"src/main.w").write_text(program)
        for scope,quota in product(((),("--main-flow-only",),("--declared-package",)),
                ((),("--max-errors","2"),("--all-errors",))):
            actual=subprocess.run([cli,"check",*scope,*quota],cwd=root,capture_output=True,timeout=15)
            failed=refute and scope!=("--main-flow-only",)
            expected=(245,b"",b"WIDE") if failed else (0,b"",b"")
            assert (actual.returncode,actual.stdout,actual.stderr)==expected,(target,ty,bound,delta,refute,scope,quota,actual)
            dest=root/".wosy/outputs/check"
            files={f.stem:json.loads(f.read_text()) for f in dest.glob("*.json")}
            expected_files={key:{"type":{"kind":ty},"value":number}
                for key,number in (("before",1),("after",1+delta))} if failed else {}
            assert files==expected_files,(files,expected_files)
            for f in dest.glob("*.json"):f.unlink()
            n+=1
print(f"{n} contextual interval checks preserve the exact preimage and update")
