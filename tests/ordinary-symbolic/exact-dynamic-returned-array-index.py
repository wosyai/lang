"""Dynamic fixed-array read preserves the original provider relation."""
from itertools import product
from pathlib import Path
import json
import subprocess
import sys
import tempfile

cli=Path(sys.argv[1]).resolve(strict=True)
manifest=Path(__file__).with_name("exact-local-array-cells-quota.py").read_text().split('manifest = """',1)[1].split('"""',1)[0]
narrow='{.stdout="";.stderr="RESULT-INDEX";.code=91;.files=[];}'
demand='{.stdout="";.stderr="RESULT-CELL";.code=92;.files=[{.path="v.json";.state=v;}];}'
count=0
for target,reached,coordinate,write,fail,scope,quota in product(
    ("native","wasm-wasip1"),(False,True),(0,1),(False,True),(False,True),
    ((),("--main-flow-only",),("--declared-package",)),((),("--max-errors","2"),("--all-errors",)),
):
    start=f"audit(7,{coordinate});" if reached else ""
    compare="!=" if fail else "=="
    arm_value="n" if coordinate==0 else "5"
    expected=8 if write else 7 if coordinate==0 else 5
    activity=(f"""i8 saved=data[i];
    data[i]=8;
    i8 v=data[i];
    i8 fresh=data[1];
    core.require((i==0&&fresh==5)||(i==1&&fresh==8),{demand});""" if write else "i8 v=data[i];")
    assertion=(f"core.require(saved=={arm_value},{demand});core.require(v{compare}8,{demand});" if write
        else f"core.require(v{compare}{arm_value},{demand});")
    with tempfile.TemporaryDirectory(prefix="dev3-dynamic-returned-cell-") as d:
        p=Path(d); (p/"src").mkdir()
        (p/"wosy.toml").write_text(manifest.format(output=target))
        (p/"src/main.w").write_text(f"""%%start
i8[2](i8) build=fn(n){{[n,5]}};
unit(i8,u64) audit=fn(n,i){{
    core.narrow(i<2,{narrow});
    i8[2] data=build(n);
    {activity}
    if(n==7){{if(i=={coordinate}){{{assertion}}};}};
}};
{start}
%%end""")
        r=subprocess.run([cli,"check",*scope,*quota],cwd=p,capture_output=True,timeout=20)
        rejected=fail and (reached or scope!=("--main-flow-only",))
        result=(92,b"",b"RESULT-CELL") if rejected else (0,b"",b"")
        assert (r.returncode,r.stdout,r.stderr)==result,(target,reached,coordinate,write,fail,scope,quota,r)
        value=p/".wosy/outputs/check/v.json"
        assert value.is_file()==rejected,r
        if rejected:
            assert json.loads(value.read_text())=={"type":{"kind":"i8"},"value":expected},r
        assert not list(p.rglob("artifact-manifest.json"))
        count+=1
print(f"{count} dynamic indices use original producer cell and exact authored failures")
