"""Checked closure write consumes the original cell and real argument before publishing."""
from itertools import product
from pathlib import Path
import json
import subprocess
import sys
import tempfile

cli=Path(sys.argv[1]).resolve(strict=True)
manifest=Path(__file__).with_name("exact-local-array-cells-quota.py").read_text().split('manifest = """',1)[1].split('"""',1)[0]
narrow='{.stdout="";.stderr="CAPTURE-DOMAIN";.code=86;.files=[];}'
alias='{.stdout="";.stderr="CAPTURE-ASSIGNMENT";.code=87;.files=[];}'
negate='{.stdout="";.stderr="CAPTURE-CALCULATED";.code=88;.files=[{.path="first.json";.state=first;},{.path="cell.json";.state=cell;}];}'
count=0
for target,called,oper,fail,scope,quota in product(
    ("native","wasm-wasip1"),(False,True),("+","-"),(False,True),
    ((),("--main-flow-only",),("--declared-package",)),((),("--max-errors","2"),("--all-errors",)),
):
    call="audit(4);" if called else ""
    first,second=(6,7) if oper=="+" else (-2,-3)
    relation="!=" if fail else "=="
    with tempfile.TemporaryDirectory(prefix="dev3-arithmetic-capture-") as f:
        p=Path(f); (p/"src").mkdir()
        (p/"wosy.toml").write_text(manifest.format(output=target))
        (p/"src/main.w").write_text(f"""%%start
unit(i8) audit=fn(n){{
    core.narrow(n>=-8,{narrow});
    core.narrow(n<=8,{narrow});
    i8 cell=2;
    i8(i8) accumulate=fn(value){{cell=cell{oper}value; cell}};
    i8 first=accumulate(n);
    i8 before=cell;
    i8 second=accumulate(1);
    core.require(first==before,{alias});
    core.require(second==cell,{alias});
    if(n==4){{core.require(first=={first},{alias});core.require(second{relation}{second},{negate});}};
}};
{call}
%%end""")
        r=subprocess.run([cli,"check",*scope,*quota],cwd=p,capture_output=True,timeout=20)
        rejected=fail and (called or scope!=("--main-flow-only",))
        expected=(88,b"",b"CAPTURE-CALCULATED") if rejected else (0,b"",b"")
        assert (r.returncode,r.stdout,r.stderr)==expected,(target,called,oper,fail,scope,quota,r)
        for filename,value in (("first.json",first),("cell.json",second)):
            path=p/".wosy/outputs/check"/filename
            assert path.is_file()==rejected,r
            if rejected:
                assert json.loads(path.read_text())=={"type":{"kind":"i8"},"value":value},r
        assert not list(p.rglob("artifact-manifest.json"))
        count+=1
print(f"{count} arithmetic capture writes retain their typed old-state dependencies")
