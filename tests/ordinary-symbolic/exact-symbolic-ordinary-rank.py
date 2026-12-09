"""Arbitrary ordinary rank callers preserve original typed result relations."""
from itertools import product
from pathlib import Path
import json
import subprocess
import sys
import tempfile

cli=Path(sys.argv[1]).resolve(strict=True)
fixtures=Path(sys.argv[2]).resolve(strict=True) if len(sys.argv)>2 else Path(__file__).parent
manifest=(fixtures/"exact-local-array-cells-quota.py").read_text().split('manifest = """',1)[1].split('"""',1)[0]
not_equal='{.stdout="";.stderr="BAD-RANK-TRANSFER";.code=115;.files=[];}'
report='{.stdout="";.stderr="RANK-WITNESS";.code=116;.files=[{.path="rank.json";.state=y;}];}'
count=0
for target,(ty,point),return_rank,two,active,bad,scope,quota in product(
    ("native","wasm-wasip1"),(("i8",-7),("i64",-14),("u64",2)),
    (False,True),(False,True),(False,True),(False,True),
    ((),("--main-flow-only",),("--declared-package",)),((),("--max-errors","2"),("--all-errors",)),
):
    picked=min(point,0) if return_rank else 17
    if point>=0:
        actual=point
    else:
        actual=point
    if return_rank:
        leaf="n"
        if two:
            # The other caller input must have a legitimate use in all examples.
            terminal_else="n"
        else:
            terminal_else="n"
        if ty.startswith("u"):
            law=f"core.require(y==0,{not_equal});"
        else:
            law=f"if(n<=0){{core.require(y==n,{not_equal});}}else{{core.require(y==0,{not_equal});}};"
    else:
        leaf="seed"
        terminal_else=leaf
        law=f"core.require(y==seed,{not_equal});"
    if two:
        invariant="n,m" if return_rank else "n,m,seed"
        second="walk(n,m-1)" if return_rank else "walk(n,m-1,seed)"
        first="walk(n-1,m)" if return_rank else "walk(n-1,m,seed)"
        residual=f"if(m>0){{{second}}}else{{{terminal_else}}}"
        if return_rank:
            signature=f"{ty},{ty}"
            call=f"{actual},2"
        else:
            signature=f"{ty},{ty},{ty}"
            call=f"{actual},2,17"
    else:
        residual=leaf
        if return_rank:
            invariant="n";signature=ty;first="walk(n-1)";call=str(actual)
        else:
            invariant="n,seed";signature=f"{ty},{ty}";first="walk(n-1,seed)";call=f"{actual},17"
    picked_case=f"core.require(y{'!=' if bad else '=='}{picked},{report});"
    if not return_rank:
        picked_case=f"if(seed==17){{{picked_case}}};"
    # Pin both ranks for these single-witness assertions. The law
    # above is still checked over the unrestricted argument domain.
    # The depth-quota suite separately checks multiple histories.
    chosen=f"n=={point}" + (" && m==2" if two else "")
    with tempfile.TemporaryDirectory(prefix="dev3-projected-rank-") as d:
        p=Path(d); (p/"src").mkdir(); (p/"wosy.toml").write_text(manifest.format(output=target))
        (p/"src/main.w").write_text(f"""%%start
{ty}({signature}) walk=fn({invariant}){{if(n>0){{{first}}}else{{{residual}}}}};
unit({signature}) inspect=fn({invariant}){{{ty} y=walk({invariant});{law}
if({chosen}){{{picked_case}}};
}};
{"inspect("+call+");" if active else ""}
%%end""")
        r=subprocess.run([cli,"check",*scope,*quota],cwd=p,capture_output=True,timeout=30)
        fail=bad and (active or scope!=("--main-flow-only",))
        expected=(116,b"",b"RANK-WITNESS") if fail else (0,b"",b"")
        assert (r.returncode,r.stdout,r.stderr)==expected,(target,ty,return_rank,two,active,bad,scope,quota,r)
        f=p/".wosy/outputs/check/rank.json"
        assert f.is_file()==fail,r
        if fail: assert json.loads(f.read_text())=={"type":{"kind":ty},"value":picked},r
        assert not list(p.rglob("artifact-manifest.json"))
        count+=1
for target,(ty,point),active,bad,scope,quota in product(
    ("native","wasm-wasip1"),(("i8",-7),("i64",-14),("u64",2)),(False,True),(False,True),
    ((),("--main-flow-only",),("--declared-package",)),((),("--max-errors","2"),("--all-errors",)),
):
    picked=min(point,0)
    law=(f"core.require(y==0,{not_equal});" if ty.startswith("u") else
        f"if(n<=0){{core.require(y==n,{not_equal});}}else{{core.require(y==0,{not_equal});}};")
    picked_case=f"core.require(y{'!=' if bad else '=='}{picked},{report});"
    with tempfile.TemporaryDirectory(prefix="dev3-projected-aliased-rank-") as d:
        p=Path(d); (p/"src").mkdir(); (p/"wosy.toml").write_text(manifest.format(output=target))
        (p/"src/main.w").write_text(f"""%%start
{ty}({ty},{ty}) walk=fn(n,m){{if(n>0){{walk(n-1,m)}}else{{if(m>0){{walk(n,m-1)}}else{{n}}}}}};
unit({ty},{ty}) inspect=fn(n,anchor){{{ty} y=walk(n,n);{law}
if(n=={point} && anchor==17){{{picked_case}}};
}};
{"inspect("+str(point)+",17);" if active else ""}
%%end""")
        r=subprocess.run([cli,"check",*scope,*quota],cwd=p,capture_output=True,timeout=30)
        fail=bad and (active or scope!=("--main-flow-only",))
        expected=(116,b"",b"RANK-WITNESS") if fail else (0,b"",b"")
        assert (r.returncode,r.stdout,r.stderr)==expected,("co-referent",target,ty,active,bad,scope,quota,r)
        f=p/".wosy/outputs/check/rank.json"
        assert f.is_file()==fail,r
        if fail: assert json.loads(f.read_text())=={"type":{"kind":ty},"value":picked},r
        assert not list(p.rglob("artifact-manifest.json"))
        count+=1
print(f"{count} actual and arbitrary ordinary rank callers preserve the exact related value, including co-referent formals")
