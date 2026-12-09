"""Lexical summary is chosen from the actual descriptor and all typed arguments."""
from itertools import product
from pathlib import Path
import json
import subprocess
import sys
import tempfile

cli=Path(sys.argv[1]).resolve(strict=True)
manifest=Path(__file__).with_name("exact-local-array-cells-quota.py").read_text().split('manifest = """',1)[1].split('"""',1)[0]
required='{.stdout="";.stderr="ARGUMENT-ROSTER";.code=89;.files=[];}'
witness='{.stdout="";.stderr="CLOSURE-WIDTH";.code=90;.files=[{.path="said.json";.state=said;}];}'
shapes={
    0: ("i8() view=fn{n};", "view()"),
    2: ("i8(i8,i8) view=fn(a,b){if(a==4){n}else{b}};", "view(4,5)"),
    3: ("i8(i8,i8,i8) view=fn(a,b,c){if(a==4){if(b==5){n}else{c}}else{c}};", "view(4,5,6)"),
}
count=0
for target,reached,arity,fail,scope,quota in product(
    ("native","wasm-wasip1"),(False,True),shapes,(False,True),
    ((),("--main-flow-only",),("--declared-package",)),((),("--max-errors","2"),("--all-errors",)),
):
    define,call=shapes[arity]
    start="audit(7);" if reached else ""
    op="!=" if fail else "=="
    with tempfile.TemporaryDirectory(prefix="dev3-closure-argument-width-") as folder:
        p=Path(folder); (p/"src").mkdir()
        (p/"wosy.toml").write_text(manifest.format(output=target))
        (p/"src/main.w").write_text(f"""%%start
unit(i8) audit=fn(n){{
    {define}
    i8 said={call};
    core.require(said==n,{required});
    if(n==7){{core.require(said{op}7,{witness});}};
}};
{start}
%%end""")
        r = subprocess.run([cli,"check",*scope,*quota],cwd=p,capture_output=True,timeout=20)
        rejected=fail and (reached or scope!=("--main-flow-only",))
        expected=(90,b"",b"CLOSURE-WIDTH") if rejected else (0,b"",b"")
        assert (r.returncode,r.stdout,r.stderr)==expected,(target,reached,arity,fail,scope,quota,r)
        path=p/".wosy/outputs/check/said.json"
        assert path.is_file()==rejected,r
        if rejected:
            assert json.loads(path.read_text())=={"type":{"kind":"i8"},"value":7},r
        assert not list(p.rglob("artifact-manifest.json"))
        count+=1
print(f"{count} lexical closure checks preserve arguments at zero, two, and three explicit slots")
