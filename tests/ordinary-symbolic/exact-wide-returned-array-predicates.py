"""Use retained original wide arguments and exact two-literal providers."""
from itertools import product
from pathlib import Path
import json
import subprocess
import sys
import tempfile

cli=Path(sys.argv[1]).resolve(strict=True)
manifest=Path(__file__).with_name("exact-local-array-cells-quota.py").read_text().split('manifest = """',1)[1].split('"""',1)[0]
bound='{.stderr="INDEX";.stdout="";.code=99;.files=[];}'
report='{.stderr="WIDE-RETURNED-CELLS";.stdout="";.code=102;.files=[{.path="i.json";.state=i;},{.path="j.json";.state=j;}];}'
count=0
for target,route,fail,scope,quota in product(
    ("native","wasm-wasip1"),("literal","wide","arbitrary"),(False,True),
    ((),("--main-flow-only",),("--declared-package",)),((),("--max-errors","2"),("--all-errors",)),
):
    comparing="<=" if fail else ">="
    if route=="literal":
        function="unit(u64,u64) audit=fn(i,j)"
        call="provide(2,5)"
        inspect=f"core.require(data[j]{comparing}data[i],{report});"
        startup="audit(0,1);"
    else:
        function="unit(i64,i64,u64,u64) audit=fn(n,m,i,j)"
        call="provide(n,m)"
        inspect=(f"if(i==0){{if(j==1){{if(n<m){{core.require(data[j]{comparing}data[i],{report});}};}};}};")
        startup="audit(2,5,0,1);" if route=="wide" else ""
    with tempfile.TemporaryDirectory(prefix="dev3-wide-returned-cell-") as d:
        p=Path(d); (p/"src").mkdir()
        (p/"wosy.toml").write_text(manifest.format(output=target))
        (p/"src/main.w").write_text(f"""%%start
i64[3](i64,i64) provide=fn(n,m){{[n,m,7]}};
{function}{{
    core.narrow(i<3,{bound});
    core.narrow(j<3,{bound});
    i64[3] data={call};
    {inspect}
}};
{startup}
%%end""")
        r=subprocess.run([cli,"check",*scope,*quota],cwd=p,capture_output=True,timeout=20)
        rejected=fail and (route!="arbitrary" or scope!=("--main-flow-only",))
        result=(102,b"",b"WIDE-RETURNED-CELLS") if rejected else (0,b"",b"")
        assert (r.returncode,r.stdout,r.stderr)==result,(target,route,fail,scope,quota,r)
        for key,position in [("i",0),("j",1)]:
            file=p/f".wosy/outputs/check/{key}.json"
            assert file.is_file()==rejected,r
            if rejected:
                assert json.loads(file.read_text())=={"type":{"kind":"u64"},"value":position},r
        assert not list(p.rglob("artifact-manifest.json"))
        count+=1
print(f"{count} returned-cell comparisons retain original literal inputs and wide symbolic order")

# Neither prior source predicate restricts the signed values; their full
# domains are related directly at the two typed selected coordinates.
for target,quota in product(("native","wasm-wasip1"),((),("--max-errors","2"),("--all-errors",))):
    with tempfile.TemporaryDirectory(prefix="dev3-wide-returned-independent-order-") as d:
        p=Path(d); (p/"src").mkdir()
        (p/"wosy.toml").write_text(manifest.format(output=target))
        (p/"src/main.w").write_text(f"""%%start
i64[3](i64,i64) provide=fn(n,m){{[n,m,7]}};
unit(i64,i64,u64,u64) audit=fn(n,m,i,j){{
  core.narrow(i<3,{bound});
  core.narrow(j<3,{bound});
  i64[3] data=provide(n,m);
  if(i==0){{if(j==1){{core.require(data[i]<data[j],{report});}};}};
}};
%%end""")
        r=subprocess.run([cli,"check","--declared-package",*quota],cwd=p,capture_output=True,timeout=20)
        assert (r.returncode,r.stdout,r.stderr)==(102,b"",b"WIDE-RETURNED-CELLS"),(target,quota,r)
        for key,position in [("i",0),("j",1)]:
            file=p/f".wosy/outputs/check/{key}.json"
            assert json.loads(file.read_text())=={"type":{"kind":"u64"},"value":position}
        assert not list(p.rglob("artifact-manifest.json"))
        count+=1
print(f"{count} including exhaustive-width relations with no prior ordering predicate")
