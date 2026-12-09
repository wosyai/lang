"""Rank inference follows an original reached nested call and records its result."""
from itertools import product
from pathlib import Path
import json
import subprocess
import sys
import tempfile

cli=Path(sys.argv[1]).resolve(strict=True)
fixtures=Path(sys.argv[2]).resolve(strict=True) if len(sys.argv)>2 else Path(__file__).parent
manifest=(fixtures/"exact-local-array-cells-quota.py").read_text().split('manifest = """',1)[1].split('"""',1)[0]
failure='{.stdout="";.stderr="NESTED-RANK";.code=116;.files=[{.path="rank.json";.state=y;}];}'
targets=("native","wasm-wasip1")
scopes=((),("--main-flow-only",),("--declared-package",))
quotas=((),("--max-errors","2"),("--all-errors",))
count=0
for target,n,m,two,wrapper,bad,scope,quota in product(
    targets,(0,3,18446744073709551615),(0,8),(False,True),(False,True),(False,True),scopes,quotas,
):
    with tempfile.TemporaryDirectory(prefix="dev3-nested-rank-") as d:
        p=Path(d); (p/"src").mkdir()
        (p/"wosy.toml").write_text(manifest.format(output=target))
        if two:
            fn='u64(u64,u64,u64) walk=fn(n,m,keep){if(n>0){walk(n-1,m,keep)}else{if(m>0){walk(n,m-1,keep)}else{keep}}};'
            formals="n,m,keep"
            types="u64,u64,u64"
            args=f"{n},{m},7"
        else:
            fn='u64(u64,u64) walk=fn(n,keep){if(n==0){keep}else{walk(n-1,keep)}};'
            formals="n,keep"
            types="u64,u64"
            args=f"{n},7"
        name="relay" if wrapper else "check_rank"
        relay=f"unit({types}) relay=fn({formals}){{check_rank({formals});}};" if wrapper else ""
        op="!=" if bad else "=="
        (p/"src/main.w").write_text(f"""%%start
{fn}
unit({types}) check_rank=fn({formals}){{u64 y=walk({formals});core.require(y{op}keep,{failure});}};
{relay}
{name}({args});
%%end""")
        r=subprocess.run([cli,"check",*scope,*quota],cwd=p,capture_output=True,timeout=30)
        expected=(116,b"",b"NESTED-RANK") if bad else (0,b"",b"")
        assert (r.returncode,r.stdout,r.stderr)==expected,(target,n,m,two,wrapper,bad,scope,quota,r)
        state=p/".wosy/outputs/check/rank.json"
        assert state.is_file()==bad,r
        if bad: assert json.loads(state.read_text())=={"type":{"kind":"u64"},"value":7},r
        assert not list(p.rglob("artifact-manifest.json"))
        count+=1
print(f"{count} real nested ordinary rank return checks retain typed caller result and startup history")
