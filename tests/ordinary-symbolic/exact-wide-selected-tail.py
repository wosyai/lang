"""One actual or independently entered closure return uses its original selected input."""
from itertools import product
from pathlib import Path
import json
import subprocess
import sys
import tempfile

cli=Path(sys.argv[1]).resolve(strict=True)
fixtures=Path(sys.argv[2]).resolve(strict=True) if len(sys.argv)>2 else Path(__file__).parent
manifest=(fixtures/"exact-local-array-cells-quota.py").read_text().split('manifest = """',1)[1].split('"""',1)[0]
without='{.stdout="";.stderr="WRONG-SELECTED-INPUT";.code=112;.files=[];}'
with_file='{.stdout="";.stderr="WIDE-SELECTED";.code=113;.files=[{.path="actual.json";.state=selected;}];}'
targets=("native","wasm-wasip1")
scopes=((),("--main-flow-only",),("--declared-package",))
quotas=((),("--max-errors","2"),("--all-errors",))
count=0
selection=[(ty,arity,index) for ty,arity in (("i8",3),("i64",4)) for index in range(arity)]
for target,(ty,arity,index),active,bad,scoped_namespace,scope,quota,ordered in product(
    targets,selection,(False,True),(False,True),("module","sibling","dependency"),scopes,quotas,(False,True),
):
    # The last selected argument is independent of the ordered pair.
    # Its identity must survive crossing the child frame without dropping
    # the joint comparison that admitted the call.
    if ordered and (scoped_namespace!="module" or index!=arity-1): continue
    with tempfile.TemporaryDirectory(prefix="dev3-wide-selected-") as d:
        p=Path(d); (p/"src").mkdir()
        config=manifest.format(output=target)
        formals="abcd"[:arity]
        params=",".join([ty]*arity)
        names=",".join(formals)
        values=["11","-9","23","-37"][:arity]
        value=int(values[index])
        leaf=formals[-1]
        for pos in reversed(range(arity-1)):
            leaf=f"if(selector=={pos}){{{formals[pos]}}}else{{{leaf}}}"
        factory=f"{ty}(i8)({params}) make=fn({names}){{{ty}(i8) read=fn(selector){{{leaf}}};read}};"
        name="make" if scoped_namespace=="module" else "dep.make"
        if scoped_namespace=="sibling":
            (p/"src/dep.w").write_text("%%start\n"+factory+"\n%%end")
            factory='dep=namespace app "dep.w";'
        elif scoped_namespace=="dependency":
            other=p/"other"; (other/"src").mkdir(parents=True)
            (other/"wosy.toml").write_text(config.replace('name = "app"','name = "other"'))
            (other/"src/main.w").write_text("%%start\n"+factory+"\n%%end")
            factory='dep=namespace other "main.w";'
            config+='\n[dependencies.other]\npath="other"\n'
        start="inspect("+",".join(values)+");" if active else ""
        op="!=" if bad else "=="
        start_guard="if(a>b){" if ordered else ""
        stop_guard="};" if ordered else ""
        (p/"wosy.toml").write_text(config)
        (p/"src/main.w").write_text(f"""%%start
{factory}
{ty}({params}) captured=fn({names}){{{ty}(i8) read={name}({names});read({index})}};
unit({params}) inspect=fn({names}){{
  {start_guard}
  {ty} selected=captured({names});
  core.require(selected=={formals[index]},{without});
  if({formals[index]}=={value}){{core.require(selected{op}{value},{with_file});}};
  {stop_guard}
}};
{start}
%%end""")
        r=subprocess.run([cli,"check",*scope,*quota],cwd=p,capture_output=True,timeout=20)
        rejected=bad and (active or scope!=("--main-flow-only",))
        expected=(113,b"",b"WIDE-SELECTED") if rejected else (0,b"",b"")
        assert (r.returncode,r.stdout,r.stderr)==expected,(target,ty,arity,index,active,bad,scoped_namespace,scope,quota,ordered,r)
        state=p/".wosy/outputs/check/actual.json"
        assert state.is_file()==rejected,r
        if rejected: assert json.loads(state.read_text())=={"type":{"kind":ty},"value":value},r
        assert not list(p.rglob("artifact-manifest.json"))
        count+=1
print(f"{count} typed wide selected closure returns preserve the original input and selected report")
