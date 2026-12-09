"""A wide callable's original selector cuts its exact input region into two return lanes."""
from itertools import product
from pathlib import Path
import json
import subprocess
import sys
import tempfile

cli=Path(sys.argv[1]).resolve(strict=True)
fixtures=Path(sys.argv[2]).resolve(strict=True) if len(sys.argv)>2 else Path(__file__).parent
manifest=(fixtures/"exact-local-array-cells-quota.py").read_text().split('manifest = """',1)[1].split('"""',1)[0]
no='{.stdout="";.stderr="WRONG-LANE";.code=112;.files=[];}'
report='{.stdout="";.stderr="WIDE-LANE";.code=113;.files=[{.path="actual.json";.state=selected;}];}'
targets=("native","wasm-wasip1")
scopes=((),("--main-flow-only",),("--declared-package",))
quotas=((),("--max-errors","2"),("--all-errors",))
count=0
for target,(ty,width),take_left,active,bad,scope,quota in product(
    targets,(("i8",3),("i64",4)),(False,True),(False,True),(False,True),scopes,quotas,
):
    with tempfile.TemporaryDirectory(prefix="dev3-wide-lane-") as d:
        p=Path(d); (p/"src").mkdir()
        (p/"wosy.toml").write_text(manifest.format(output=target))
        names="abcd"[:width]
        selector=names[-1]
        inputs=",".join(names)
        types=",".join([ty]*width)
        a,b=7,-9
        args=",".join(str(value) for value in ([a,b]+[123]*(width-3)+[-1 if take_left else 1]))
        start=f"inspect({args});" if active else ""
        op="!=" if bad else "=="
        right,value=("b",b) if width==3 else ("c",123)
        positive="" if take_left else f"if({right}=={value}){{core.require(selected{op}{value},{report});}};"
        negative=f"if(a=={a}){{core.require(selected{op}{a},{report});}};" if take_left else ""
        factory_args="a,b" if width==3 else "a,b,c"
        factory_types=",".join([ty]*(width-1))
        inner="b" if width==3 else "if(v==0){b}else{c}"
        check_other=f"core.require(selected==b,{no});"
        if width==4:
            check_other=f"if({selector}==0){{core.require(selected==b,{no});}}else{{core.require(selected==c,{no});{positive}}};"
        else:
            check_other+=positive
        (p/"src/main.w").write_text(f"""%%start
{ty}({ty})({factory_types}) make=fn({factory_args}){{{ty}({ty}) read=fn(v){{if(v<0){{a}}else{{{inner}}}}};read}};
{ty}({types}) captured=fn({inputs}){{{ty}({ty}) read=make({factory_args});read({selector})}};
unit({types}) inspect=fn({inputs}){{{ty} selected=captured({inputs});
if({selector}<0){{core.require(selected==a,{no});{negative}}}else{{{check_other}}};
}};
{start}
%%end""")
        r=subprocess.run([cli,"check",*scope,*quota],cwd=p,capture_output=True,timeout=30)
        rejected=bad and (active or scope!=("--main-flow-only",))
        expected=(113,b"",b"WIDE-LANE") if rejected else (0,b"",b"")
        assert (r.returncode,r.stdout,r.stderr)==expected,(target,ty,width,take_left,active,bad,scope,quota,r)
        state=p/".wosy/outputs/check/actual.json"
        assert state.is_file()==rejected,r
        if rejected: assert json.loads(state.read_text())=={"type":{"kind":ty},"value":a if take_left else value},r
        assert not list(p.rglob("artifact-manifest.json"))
        count+=1
print(f"{count} independent and reached wide return cases verify the selected exact branch")
