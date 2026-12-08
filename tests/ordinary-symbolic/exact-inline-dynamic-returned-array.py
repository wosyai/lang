"""Original dynamic array reads in short-circuit predicates."""
from itertools import product
from pathlib import Path
import json
import subprocess
import sys
import tempfile

cli=Path(sys.argv[1]).resolve(strict=True)
manifest=Path(__file__).with_name("exact-local-array-cells-quota.py").read_text().split('manifest = """',1)[1].split('"""',1)[0]
restrict='{.stdout="";.stderr="INDEX";.code=91;.files=[];}'
reject='{.stdout="";.stderr="INLINE-INDEX";.code=96;.files=[{.path="index.json";.state=i;}];}'
count=0
for target,reached,compound,fail,scope,quota in product(
    ("native","wasm-wasip1"),(False,True),(False,True),(False,True),
    ((),("--main-flow-only",),("--declared-package",)),((),("--max-errors","2"),("--all-errors",)),
):
    start="audit(7,0);" if reached else ""
    op="!=" if fail else "=="
    predicate=f"data[i]{op}n"
    guards=f"if(n==7){{if(i==0){{core.require({predicate},{reject});}};}};"
    if compound:
        guards=f"core.require((n!=7||i!=0)||{predicate},{reject});"
    with tempfile.TemporaryDirectory(prefix="dev3-returned-cell-inline-") as d:
        p=Path(d); (p/"src").mkdir()
        (p/"wosy.toml").write_text(manifest.format(output=target))
        (p/"src/main.w").write_text(f"""%%start
i8[2](i8) make=fn(n){{[n,5]}};
unit(i8,u64) audit=fn(n,i){{
    core.narrow(i<2,{restrict});
    i8[2] data=make(n);
    {guards}
}};
{start}
%%end""")
        r=subprocess.run([cli,"check",*scope,*quota],cwd=p,capture_output=True,timeout=20)
        rejected=fail and (reached or scope!=("--main-flow-only",))
        expected=(96,b"",b"INLINE-INDEX") if rejected else (0,b"",b"")
        assert (r.returncode,r.stdout,r.stderr)==expected,(target,reached,compound,fail,scope,quota,r)
        state=p/".wosy/outputs/check/index.json"
        assert state.is_file()==rejected,r
        if rejected:
            assert json.loads(state.read_text())=={"type":{"kind":"u64"},"value":0},r
        assert not list(p.rglob("artifact-manifest.json"))
        count+=1
print(f"{count} inline dynamic array comparisons use original indexed cells and ordered conditions")

# Splitting an abstract coordinate must not manufacture extra source
# failure paths or lose the rest of a witness for the same path.
for target,quota in product(("native","wasm-wasip1"),((),("--max-errors","2"),("--all-errors",))):
    with tempfile.TemporaryDirectory(prefix="dev3-inline-array-one-path-") as d:
        p=Path(d); (p/"src").mkdir()
        (p/"wosy.toml").write_text(manifest.format(output=target))
        (p/"src/main.w").write_text(f"""%%start
i8[2](i8) make=fn(n){{[n,5]}};
unit(i8,u64) audit=fn(n,i){{
    core.narrow(i<2,{restrict});
    i8[2] data=make(n);
    core.require(data[i]!=data[i],{reject});
}};
%%end""")
        r=subprocess.run([cli,"check",*quota],cwd=p,capture_output=True,timeout=20)
        assert (r.returncode,r.stdout,r.stderr)==(96,b"",b"INLINE-INDEX"),(target,quota,r)
        value=json.loads((p/".wosy/outputs/check/index.json").read_text())
        assert value=={"type":{"kind":"u64"},"value":{"kind":"range","minimum":0,"maximum":1}},(target,quota,value)
        assert not list(p.rglob("artifact-manifest.json"))
        count+=1
print(f"{count} including one complete witness across two physical indices on one semantic path")

# The operands may name two independently retained in-range coordinates.
# All six order relations use the original cells, including the diagonal.
from operator import eq, ge, gt, le, lt, ne
relations={"<":lt,">":gt,"<=":le,">=":ge,"==":eq,"!=":ne}
value=(2,5,7)
witness='{.stderr="CELL-ORDER";.stdout="";.code=101;.files=[{.path="i.json";.state=i;},{.path="j.json";.state=j;}];}'
for target,relation,i,j in product(("native","wasm-wasip1"),relations,range(3),range(3)):
    with tempfile.TemporaryDirectory(prefix="dev3-inline-array-two-coordinates-") as d:
        p=Path(d); (p/"src").mkdir()
        (p/"wosy.toml").write_text(manifest.format(output=target))
        (p/"src/main.w").write_text(f"""%%start
i8[3](i8) make=fn(n){{[n,5,7]}};
unit(u64,u64) audit=fn(i,j){{
    core.narrow(i<3,{restrict});
    core.narrow(j<3,{restrict});
    i8[3] data=make(2);
    core.require(data[i]{relation}data[j],{witness});
}};
audit({i},{j});
%%end""")
        r=subprocess.run([cli,"check","--main-flow-only"],cwd=p,capture_output=True,timeout=20)
        good=relations[relation](value[i],value[j])
        assert (r.returncode,r.stdout,r.stderr)==(
            (0,b"",b"") if good else (101,b"",b"CELL-ORDER")),(target,relation,i,j,r)
        for key,position in [("i",i),("j",j)]:
            file=p/f".wosy/outputs/check/{key}.json"
            assert file.is_file()==(not good),r
            if not good:
                assert json.loads(file.read_text())=={"type":{"kind":"u64"},"value":position},r
        assert not list(p.rglob("artifact-manifest.json"))
        count+=1
print(f"{count} including all pairs of typed selections and six order relations")
