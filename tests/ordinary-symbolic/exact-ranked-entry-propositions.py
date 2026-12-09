"""Required authored show is decided on the original recursive leaf, before its citation."""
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
for backend,scope,limit,entry,claim in product(
    ('native','wasm-wasip1'),((),('--main-flow-only',),('--declared-package',)),
    ((),('--max-errors','2'),('--all-errors',)),(None,0,4,10**15),
    ('p>=1','p>=3'),
):
    startup=(f'u8 value=down({entry},2); core.require(value==7,{{.stdout="";.stderr="RETURN";.code=111;.files=[];}});'
        if entry is not None else '')
    program=f"""%%start
u8(u64,u8) down=fn(p,s){{if(p>0){{down(p-1,s)}}else{{7}}}};
proof rank for down(p,s)->(out) where(s<=3) ensures(out==7) decreases(p,s) {{
    if(p>0){{core.show({claim});core.use(rank(p-1,s));}}else{{core.show(out==7);}}
}}
{startup}
%%end"""
    with tempfile.TemporaryDirectory(prefix='dev3-ranked-entry-show-') as tmp:
        root=Path(tmp)
        (root/'src').mkdir()
        (root/'src/main.w').write_text(program)
        (root/'wosy.toml').write_text(manifest.format(output=backend))
        r=subprocess.run([cli,'check',*scope,*limit],cwd=root,capture_output=True,timeout=9)
        bad=claim!='p>=1' and (entry!=0 and (entry is not None or '--main-flow-only' not in scope))
        assert (r.returncode,r.stdout)==(int(bad),b''),(backend,scope,limit,entry,claim,r)
        if bad:
            assert b"proof obligation failed" in r.stderr and b"core.show" in r.stderr,r
            if entry is not None:
                assert b"argument 1 = 2, argument 2 = 2" in r.stderr and b"applicable call" in r.stderr,r
            else:
                assert b"symbolic call entry" in r.stderr and b"applicable call" not in r.stderr,r
        else:
            assert r.stderr==b'',r
        seen+=1
print(f"{seen} ordered ranked entry-show cases")
