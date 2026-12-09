"""Exact typed recursive citations must refer to the original call at that entry."""
import subprocess,sys,tempfile
from itertools import product
from pathlib import Path
cli=Path(sys.argv[1]).expanduser().resolve()
manifest='''[package]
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
'''
matrix=0
for backend,scope,limit,citation,actual in product(
    ('native','wasm-wasip1'),((),('--main-flow-only',),('--declared-package',)),
    ((),('--max-errors','2'),('--all-errors',)),('s+1','s','3'),(True,False),
):
    startup='u16 value=descend(4,2); core.require(value==7,{.stdout="";.stderr="ORDINARY";.code=115;.files=[];});' if actual else ''
    text=f"""%%start
u16(i8,u8) descend=fn(page,slot){{
 if(page>0){{if(slot<3){{descend(page-1,slot+1)}}else{{descend(page-1,0)}}}}
 else{{if(slot>1){{descend(0,slot-2)}}else{{7}}}}
}};
proof rank for descend(p,s)->(out)
  where(p>=0 && p<=4 && s<=3) ensures(out==7) decreases(p,s){{
 if(p>0){{if(s<3){{core.use(rank(p-1,{citation}));}}else{{core.use(rank(p-1,0));}}}}
 else{{if(s>1){{core.use(rank(0,s-2));}}else{{core.show(out==7);}}}}
}}
{startup}
%%end"""
    with tempfile.TemporaryDirectory(prefix='dev3-exact-tail-cite-') as tmp:
        root=Path(tmp)
        (root/'src').mkdir()
        (root/'src/main.w').write_text(text)
        (root/'wosy.toml').write_text(manifest.format(output=backend))
        r=subprocess.run([cli,'check',*scope,*limit],cwd=root,capture_output=True,timeout=8)
        expected=int(citation!='s+1' and (actual or '--main-flow-only' not in scope))
        assert (r.returncode,r.stdout)==(expected,b''),(backend,scope,limit,citation,actual,r)
        if expected:
            assert b"the cited call does not match" in r.stderr and b"core.use" in r.stderr,r
            assert b"call returned" not in r.stderr,r
            if actual:
                args=b"argument 1 = 4, argument 2 = 2" if citation=='s' else b"argument 1 = 2, argument 2 = 0"
                assert b"applicable call" in r.stderr and args in r.stderr,r
            else:
                assert b"symbolic call entry" in r.stderr and b"applicable call" not in r.stderr,r
        else:
            assert r.stderr==b'',r
        matrix+=1
print(f"{matrix} ranked citation identity cases")

# A different expression is not a different call if the original path guard
# proves the two typed values equal. Both constructive and reached roots.
aliases=0
for backend,scope,limit,actual in product(
    ('native','wasm-wasip1'),((),('--main-flow-only',),('--declared-package',)),
    ((),('--max-errors','2'),('--all-errors',)),(False,True),
):
    startup='u8 value=descend(4,2); core.require(value==7,{.stdout="";.stderr="ORDINARY";.code=115;.files=[];});' if actual else ''
    text=f"""%%start
u8(i8,u8) descend=fn(page,slot){{
 if(page>0){{if(slot==2){{descend(page-1,slot+1)}}else{{descend(page-1,slot)}}}}
 else{{7}}
}};
proof rank for descend(p,s)->(out)
  where(p>=0 && p<=4 && s<=3) ensures(out==7) decreases(p,s){{
 if(p>0){{if(s==2){{core.use(rank(p-1,3));}}else{{core.use(rank(p-1,s));}}}}
 else{{core.show(out==7);}}
}}
{startup}
%%end"""
    with tempfile.TemporaryDirectory(prefix='dev3-exact-tail-alias-') as tmp:
        root=Path(tmp)
        (root/'src').mkdir()
        (root/'src/main.w').write_text(text)
        (root/'wosy.toml').write_text(manifest.format(output=backend))
        r=subprocess.run([cli,'check',*scope,*limit],cwd=root,capture_output=True,timeout=8)
        assert (r.returncode,r.stdout,r.stderr)==(0,b'',b''),(backend,scope,limit,actual,r)
        aliases+=1
print(f"{aliases} path-equal but syntactically different typed citations")
