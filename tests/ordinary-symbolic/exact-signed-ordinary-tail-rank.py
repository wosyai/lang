"""Positive signed ranks descend; an initially nonpositive rank stays at its actual value."""
from itertools import product
from pathlib import Path
import json
import subprocess
import sys
import tempfile

cli=Path(sys.argv[1]).resolve(strict=True)
fixtures=Path(sys.argv[2]).resolve(strict=True) if len(sys.argv)>2 else Path(__file__).parent
manifest=(fixtures/"exact-local-array-cells-quota.py").read_text().split('manifest = """',1)[1].split('"""',1)[0]
failure='{.stdout="";.stderr="SIGNED-RANK";.code=114;.files=[{.path="rank.json";.state=y;}];}'
targets=("native","wasm-wasip1")
scopes=((),("--main-flow-only",),("--declared-package",))
quotas=((),("--max-errors","2"),("--all-errors",))
cases=(
    ("i8",-128,3),("i8",-7,100),("i8",0,0),("i8",120,-7),
    ("i64",-9223372036854775808,9223372036854775807),
    ("i64",9223372036854775807,-9223372036854775808),
)
count=0
for target,(ty,n,m),returned,two,reverse,bad,scope,quota in product(
    targets,cases,("rank","seed"),(False,True),(False,True),(False,True),scopes,quotas,
):
    with tempfile.TemporaryDirectory(prefix="dev3-signed-rank-") as d:
        p=Path(d); (p/"src").mkdir()
        (p/"wosy.toml").write_text(manifest.format(output=target))
        leaf="page" if returned=="rank" else "seed"
        if two:
            recursive="walk(page,slot-1,seed)"
            residual=f"if(slot<=0){{{leaf}}}else{{{recursive}}}" if reverse else f"if(slot>0){{{recursive}}}else{{{leaf}}}"
            recursive="walk(page-1,slot,seed)"
            signature=f"{ty},{ty},{ty}"; args=f"page,slot,seed"; values=f"{n},{m},7"
        else:
            residual=leaf; recursive="walk(page-1,seed)"
            signature=f"{ty},{ty}"; args="page,seed"; values=f"{n},7"
        body=f"if(page<=0){{{residual}}}else{{{recursive}}}" if reverse else f"if(page>0){{{recursive}}}else{{{residual}}}"
        selected=min(n,0) if returned=="rank" else 7
        op="!=" if bad else "=="
        (p/"src/main.w").write_text(f"""%%start
{ty}({signature}) walk=fn({args}){{{body}}};
{ty} y=walk({values});
core.require(y{op}{selected},{failure});
%%end""")
        r=subprocess.run([cli,"check",*scope,*quota],cwd=p,capture_output=True,timeout=30)
        expected=(114,b"",b"SIGNED-RANK") if bad else (0,b"",b"")
        assert (r.returncode,r.stdout,r.stderr)==expected,(target,ty,n,m,returned,two,reverse,bad,scope,quota,r)
        state=p/".wosy/outputs/check/rank.json"
        assert state.is_file()==bad,r
        if bad: assert json.loads(state.read_text())=={"type":{"kind":ty},"value":selected},r
        assert not list(p.rglob("artifact-manifest.json"))
        count+=1
print(f"{count} exact signed tail recursions preserve the returned exhausted rank or original seed")
