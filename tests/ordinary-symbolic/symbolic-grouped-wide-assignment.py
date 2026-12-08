"""Physical conformance over wide lexical typed pair restrictions."""
import operator
from itertools import product
from pathlib import Path
import subprocess
import sys
import tempfile

cli=Path(sys.argv[1]).resolve(strict=True)
template='''
[package]
name="app"
default_target="app"
source_root="src"
[comments]
categories=[]
[builders]
[runners]
[targets.app]
root="src/main.w"
[targets.app.artifacts.main]
artifact="RuntimeStdio"
[targets.app.artifacts.main.profiles.dev]
backend="llvm"
output="{target}"
builder="never"
run_runner="never"
[targets.app.profiles.dev]
main_artifact="main"
'''
def authored(code,label):
    return f'{{.stdout="";.stderr="{label}";.code={code};.files=[];}}'
matchers={'<':operator.lt,'<=':operator.le,'==':operator.eq,'!=':operator.ne,'>=':operator.ge,'>':operator.gt}
reversed_order={'<':'>','<=':'>=','==':'==','!=':'!=','>=':'<=','>':'<'}
count=0
with tempfile.TemporaryDirectory(prefix="dev3-wide-all-relations-") as name:
    root=Path(name); (root/'src').mkdir()
    for target, relation, pair in product(('native','wasm-wasip1'),matchers,(None,(2,3),(3,2),(3,3))):
        (root/'wosy.toml').write_text(template.format(target=target))
        launcher='' if pair is None else f'audit({pair[0]},{pair[1]});'
        (root/'src/main.w').write_text(f'''%%start
(i64,i64)(i64,i64) selected=fn(a,b){{
  core.narrow(a {relation} b,{authored(192,"PRUNED")});
  a,b
}};
(i64,i64)(i64,i64) flip=fn(a,b){{b,a}};
unit(i64,i64) audit=fn(a,b){{
  i64 first=0; i64 second=0;
  first,second=selected(a,b);
  i64 old_first=first;
  i64 old_second=second;
  first,second=flip(first,second);
  core.require(second == old_first,{authored(193,"ORIGIN")});
  core.require(first == old_second,{authored(194,"ORIGIN")});
  core.require(first {reversed_order[relation]} second,{authored(195,"DETACHED")});
  core.require(false,{authored(196,"INTACT")});
}};
{launcher}
%%end''')
        for scope,quota in product(((),('--main-flow-only',),('--declared-package',)),
            ((),('--max-errors','2'),('--all-errors',))):
            proc=subprocess.run([cli,'check',*scope,*quota],cwd=root,capture_output=True,timeout=20)
            if pair is None and scope==('--main-flow-only',): expected=(0,b'')
            elif pair is not None and not matchers[relation](*pair): expected=(192,b'PRUNED')
            else: expected=(196,b'INTACT')
            assert (proc.returncode,proc.stderr)==expected and not proc.stdout,(target,relation,pair,scope,quota,proc)
            count+=1
print(f"{count} wide simultaneous assignments preserve old value identities and relational ordering")
