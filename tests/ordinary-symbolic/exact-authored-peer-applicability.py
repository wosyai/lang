"""A peer theorem is a premise only on the reached part of its original domain."""
from itertools import product
from pathlib import Path
import subprocess, sys, tempfile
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
seen=0
for backend,scope,limit,entry,peer in product(
    ('native','wasm-wasip1'),((),('--main-flow-only',),('--declared-package',)),
    ((),('--max-errors','2'),('--all-errors',)),(None,6,11,13),(10,12),
):
    startup=(f'u8 result=clamp({entry}); core.require(result<={10},{{.stdout="";.stderr="VALUE";.code=119;.files=[];}});' if entry is not None else '')
    program=f"""%%start
u8(u8) clamp=fn(value){{if(value>10){{10}}else{{value}}}};
proof clamped for clamp(x)->(out) ensures(out<=10) {{
    if(x>10){{core.use(high(x));core.rewrite(out==10,_<=10);core.show(out>=10);}}
    else{{core.show(out==x);}}
}}
proof high for clamp(input)->(out) where(input>{peer}) ensures(out==10) {{}}
{startup}
%%end"""
    with tempfile.TemporaryDirectory(prefix='dev3-case-peer-where-') as tmp:
        root=Path(tmp)
        (root/'src').mkdir()
        (root/'src/main.w').write_text(program)
        (root/'wosy.toml').write_text(manifest.format(output=backend))
        r=subprocess.run([cli,'check',*scope,*limit],cwd=root,capture_output=True,timeout=8)
        bad=peer==12 and (entry==11 or (entry is None and '--main-flow-only' not in scope))
        assert (r.returncode,r.stdout)==(int(bad),b''),(backend,scope,limit,entry,peer,r)
        if bad:
            assert r.stderr.count(b"proof obligation failed")==1 and b"core.use" in r.stderr,r
            if entry is None:
                assert b"= 11" in r.stderr and b"symbolic call entry" in r.stderr and b"applicable call" not in r.stderr,r
            else:
                assert b"clamp(11)" in r.stderr and b"applicable call" in r.stderr,r
        else:
            assert r.stderr==b'',r
        seen+=1
print(f"{seen} original peer where/applicability checks")
