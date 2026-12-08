"""Unsigned tail rank reaches zero; every other argument remains unchanged."""
from itertools import product
from pathlib import Path
import json
import subprocess
import sys
import tempfile

cli=Path(sys.argv[1]).resolve(strict=True)
fixtures=Path(sys.argv[2]).resolve(strict=True) if len(sys.argv)>2 else Path(__file__).parent
manifest=(fixtures/"exact-local-array-cells-quota.py").read_text().split('manifest = """',1)[1].split('"""',1)[0]
no='{.stdout="";.stderr="INVARIANT-RANK";.code=117;.files=[{.path="actual.json";.state=y;}];}'
targets=("native","wasm-wasip1")
scopes=((),("--main-flow-only",),("--declared-package",))
quotas=((),("--max-errors","2"),("--all-errors",))
matrix=(("u16",0),("u16",2),("u16",65),("u16",200),("u64",18446744073709551615))
count=0
for target,(ty,n),sense,counter_first,constant,bad,scope,quota in product(
    targets,matrix,(True,False),(True,False),(True,False),(True,False),scopes,quotas
):
    with tempfile.TemporaryDirectory(prefix="dev3-invariant-rank-") as d:
        p=Path(d); (p/"src").mkdir()
        (p/"wosy.toml").write_text(manifest.format(output=target))
        formals="count,seed" if counter_first else "seed,count"
        args=f"{n},7" if counter_first else f"7,{n}"
        recursive="walk(count-1,seed)" if counter_first else "walk(seed,count-1)"
        base="7" if constant else "seed"
        branches=f"if(count>0){{{recursive}}}else{{{base}}}" if sense else f"if(count==0){{{base}}}else{{{recursive}}}"
        op="!=" if bad else "=="
        (p/"src/main.w").write_text(f"""%%start
{ty}({ty},{ty}) walk=fn({formals}){{{branches}}};
{ty} y=walk({args});
core.require(y{op}7,{no});
%%end""")
        r=subprocess.run([cli,"check",*scope,*quota],cwd=p,capture_output=True,timeout=20)
        expected=(117,b"",b"INVARIANT-RANK") if bad else (0,b"",b"")
        assert (r.returncode,r.stdout,r.stderr)==expected,(target,ty,n,sense,counter_first,constant,bad,scope,quota,r)
        state=p/".wosy/outputs/check/actual.json"
        assert state.is_file()==bad,r
        if bad:
            assert json.loads(state.read_text())=={"type":{"kind":ty},"value":7},r
        assert not list(p.rglob("artifact-manifest.json"))
        count+=1
print(f"{count} ordinary tail recursions preserve the invariant result through a finite unsigned rank")
count=0
nonempty=((0,0),(1,0),(0,3),(2,3),(70,100),(18446744073709551615,18446744073709551615))
for target,(pages,slots),pass_zero,compare,bad,scope,quota in product(
    targets,nonempty,(False,True),("<=",">"),(False,True),scopes,quotas,
):
    with tempfile.TemporaryDirectory(prefix="dev3-lexicographic-rank-") as d:
        p=Path(d); (p/"src").mkdir()
        (p/"wosy.toml").write_text(manifest.format(output=target))
        old_page="0" if pass_zero else "page"
        advance_slot=f"walk({old_page},slot-1,seed)"
        residual=f"if(slot<=0){{seed}}else{{{advance_slot}}}" if compare=="<=" else f"if(slot>0){{{advance_slot}}}else{{seed}}"
        advance_page="walk(page-1,slot,seed)"
        body=f"if(page<=0){{{residual}}}else{{{advance_page}}}" if compare=="<=" else f"if(page>0){{{advance_page}}}else{{{residual}}}"
        op="!=" if bad else "=="
        (p/"src/main.w").write_text(f"""%%start
u64(u64,u64,u64) walk=fn(page,slot,seed){{{body}}};
u64 y=walk({pages},{slots},7);
core.require(y{op}7,{no});
%%end""")
        r=subprocess.run([cli,"check",*scope,*quota],cwd=p,capture_output=True,timeout=20)
        expected=(117,b"",b"INVARIANT-RANK") if bad else (0,b"",b"")
        assert (r.returncode,r.stdout,r.stderr)==expected,(target,pages,slots,pass_zero,compare,bad,scope,quota,r)
        state=p/".wosy/outputs/check/actual.json"
        assert state.is_file()==bad,r
        if bad:
            assert json.loads(state.read_text())=={"type":{"kind":"u64"},"value":7},r
        assert not list(p.rglob("artifact-manifest.json"))
        count+=1
print(f"{count} ordinary tail recursions preserve the invariant result through two lexicographic ranks")
