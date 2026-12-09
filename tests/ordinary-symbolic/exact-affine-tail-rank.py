"""A monotone accumulator proves every intermediate checked integer operation."""
from itertools import product
from pathlib import Path
import json
import subprocess
import sys
import tempfile

cli=Path(sys.argv[1]).resolve(strict=True)
fixtures=Path(sys.argv[2]).resolve(strict=True) if len(sys.argv)>2 else Path(__file__).parent
manifest=(fixtures/"exact-local-array-cells-quota.py").read_text().split('manifest = """',1)[1].split('"""',1)[0]
failure='{.stdout="";.stderr="AFFINE-RANK";.code=118;.files=[{.path="actual.json";.state=y;}];}'
targets=("native","wasm-wasip1")
scopes=((),("--main-flow-only",),("--declared-package",))
quotas=((),("--max-errors","2"),("--all-errors",))
cases=(
    ("u8","u8",0,0,23,2,-1),
    ("u8","u8",70,3,23,2,-1),
    ("u8","u8",0,70,250,2,-3),
    ("u8","i16",100,0,-500,7,-11),
    ("u8","i16",2,100,-500,13,-11),
    ("u64","u64",18446744073709551614,1,0,1,-1),
    ("u64","i64",18446744073709551615,0,-9223372036854775808,1,-1),
)
count=0
for target,(counter,acc,n,m,seed,delta1,delta2),two,reverse,bad,scope,quota in product(
    targets,cases,(False,True),(False,True),(False,True),scopes,quotas
):
    with tempfile.TemporaryDirectory(prefix="dev3-affine-rank-") as d:
        p=Path(d); (p/"src").mkdir()
        (p/"wosy.toml").write_text(manifest.format(output=target))
        want=seed+n*delta1+(m*delta2 if two else 0)
        def shift(delta):
            return (f"{delta}+seed" if reverse else f"seed+{delta}") if delta>0 else f"seed-{abs(delta)}"
        if two:
            body=f"if(page>0){{walk(page-1,slot,{shift(delta1)})}}else{{if(slot>0){{walk(page,slot-1,{shift(delta2)})}}else{{seed}}}}"
            types=f"{counter},{counter},{acc}"
            params="page,slot,seed"
            arguments=f"{n},{m},{seed}"
        else:
            body=f"if(page<=0){{seed}}else{{walk(page-1,{shift(delta1)})}}"
            types=f"{counter},{acc}"
            params="page,seed"
            arguments=f"{n},{seed}"
        op="!=" if bad else "=="
        (p/"src/main.w").write_text(f"""%%start
{acc}({types}) walk=fn({params}){{{body}}};
{acc} y=walk({arguments});
core.require(y{op}{want},{failure});
%%end""")
        r=subprocess.run([cli,"check",*scope,*quota],cwd=p,capture_output=True,timeout=30)
        expected=(118,b"",b"AFFINE-RANK") if bad else (0,b"",b"")
        assert (r.returncode,r.stdout,r.stderr)==expected,(target,counter,acc,n,m,seed,two,reverse,bad,scope,quota,r)
        state=p/".wosy/outputs/check/actual.json"
        assert state.is_file()==bad,r
        if bad: assert json.loads(state.read_text())=={"type":{"kind":acc},"value":want},r
        assert not list(p.rglob("artifact-manifest.json"))
        count+=1
print(f"{count} exact reached affine tail recursions retain typed intermediate arithmetic and witness values")
