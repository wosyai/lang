"""An uncalled original full-lane wrapper is a symbolic proof use, not a startup receipt."""
from itertools import product
from pathlib import Path
import subprocess, sys, tempfile
cli=Path(sys.argv[1]).resolve(strict=True)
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
n=0
for output,scope,limit,dormant,fault in product(
    ('native','wasm-wasip1'),((),('--main-flow-only',),('--declared-package',)),
    ((),('--max-errors','2'),('--all-errors',)),('none','return','require'),(False,True),
):
    consume={
        'none':'',
        'return':'i8(i8) dormant=fn(value){bool next=positive(value);if(next){2}else{1}};',
        'require':'unit(i8) dormant=fn(value){bool next=positive(value);core.require(next || value<0,{.stdout="";.stderr="DORMANT";.code=116;.files=[];});};',
    }[dormant]
    program=f"""%%start
bool(i8) positive=fn(value){{if(value>=0){{true}}else{{false}}}};
i8(i8) inspect=fn(value){{bool selected=positive(value);if(selected){{7}}else{{4}}}};
proof p for positive(arg)->(out) where(arg>=0) ensures({'!out' if fault else 'out'}) {{ core.show({'!out' if fault else 'out'}); }}
i8 selected_root_result=inspect(-3);
core.require(selected_root_result==4,{{.stdout="";.stderr="ACTUAL";.code=119;.files=[];}});
{consume}
%%end"""
    with tempfile.TemporaryDirectory(prefix='dev3-dormant-literal-identity-') as tmp:
        root=Path(tmp)
        (root/'src').mkdir()
        (root/'src/main.w').write_text(program)
        (root/'wosy.toml').write_text(manifest.format(output=output))
        r=subprocess.run([cli,'check',*scope,*limit],cwd=root,capture_output=True,timeout=8)
        bad=bool(fault and dormant!='none' and '--main-flow-only' not in scope)
        assert (r.returncode,r.stdout)==(int(bad),b''),(output,scope,limit,dormant,fault,r)
        if bad:
            assert b"symbolic call" in r.stderr and b"applicable call" not in r.stderr,r
        else:
            assert r.stderr==b'',r
        n+=1
print(f"{n} original dormant full-lane literal call/proof checks")

# Exhaustive mode must not turn a real independent authored failure into
# a formal-only proof pass. The startup calls a different wrapper.
authored=0
for output,scope,limit in product(
    ('native','wasm-wasip1'),((),('--main-flow-only',),('--declared-package',)),
    ((),('--max-errors','2'),('--all-errors',)),
):
    program="""%%start
bool(i8) positive=fn(n){if(n>=0){true}else{false}};
i8(i8) inspect=fn(input){bool selected=positive(input);if(selected){7}else{4}};
proof p for positive(argument)->(out) where(argument>=0) ensures(out){core.show(out);}
i8 selected_root_result=inspect(-3);
core.require(selected_root_result==4,{.stdout="";.stderr="ACTUAL";.code=119;.files=[];});
unit(i8) dormant=fn(point){bool passed=positive(point);core.require(passed,{.stdout="DECLARED";.stderr="FAIL";.code=116;.files=[];});};
%%end"""
    with tempfile.TemporaryDirectory(prefix='dev3-dormant-literal-authored-') as tmp:
        root=Path(tmp)
        (root/'src').mkdir()
        (root/'src/main.w').write_text(program)
        (root/'wosy.toml').write_text(manifest.format(output=output))
        r=subprocess.run([cli,'check',*scope,*limit],cwd=root,capture_output=True,timeout=8)
        bad='--main-flow-only' not in scope
        assert (r.returncode,r.stdout,r.stderr)==((116,b'DECLARED',b'FAIL') if bad else (0,b'',b'')),(output,scope,limit,r)
        authored+=1
print(f"{authored} original authored paths on independently used literal contexts")
