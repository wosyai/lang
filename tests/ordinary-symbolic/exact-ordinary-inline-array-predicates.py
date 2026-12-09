"""An authored condition can read the actual returned-array cell in place."""
from itertools import product
import json
from pathlib import Path
import subprocess
import sys
import tempfile

cli = Path(sys.argv[1]).resolve(strict=True)
manifest = Path(__file__).with_name("exact-local-array-cells-quota.py").read_text().split('manifest = """', 1)[1].split('"""', 1)[0]
first = '{.stdout="";.stderr="ARRAY-CELL-RELATION";.code=82;.files=[];}'
refuted = '{.stdout="";.stderr="ARRAY-CELL-PREDICATE";.code=83;.files=[{.path="array-input.json";.state=n;}];}'
count = 0
for target,reached,negated,reversed_order,cell_guard,scope,quota in product(
    ("native","wasm-wasip1"),(False,True),(False,True),(False,True),(False,True),
    ((),("--main-flow-only",),("--declared-package",)),((),("--max-errors","2"),("--all-errors",)),
):
    start = "audit(7);" if reached else ""
    gate = "result[0]==7" if cell_guard else "n==7"
    cell_type = "i32" if reversed_order else "i8"
    predicate = (
        ("9>result[1]" if negated else "9>=result[1]") if reversed_order
        else ("result[1]>9" if negated else "result[1]>=9")
    )
    with tempfile.TemporaryDirectory(prefix="dev3-inline-array-predicates-") as directory:
        p=Path(directory)
        (p/"src").mkdir()
        (p/"wosy.toml").write_text(manifest.format(output=target))
        (p/"src/main.w").write_text(f"""%%start
{cell_type}[2]({cell_type}) produce=fn(n){{if(n==7){{[n,9]}}else{{[n,10]}}}};
unit({cell_type}) audit=fn(n){{
    {cell_type}[2] result=produce(n);
    core.require(result[0]==n,{first});
    if({gate}){{core.require({predicate},{refuted});}};
}};
{start}
%%end""")
        r=subprocess.run([cli,"check",*scope,*quota],cwd=p,capture_output=True,timeout=25)
        failed=negated and (reached or scope!=("--main-flow-only",))
        expected=(83,b"",b"ARRAY-CELL-PREDICATE") if failed else (0,b"",b"")
        assert (r.returncode,r.stdout,r.stderr)==expected,(target,reached,negated,reversed_order,cell_guard,scope,quota,r)
        out=p/".wosy/outputs/check/array-input.json"
        assert out.is_file()==failed,r
        if failed:
            assert json.loads(out.read_text())=={"type":{"kind":cell_type},"value":7},r
        assert not list(p.rglob("artifact-manifest.json"))
        count+=1
print(f"{count} inline returned-array predicates retain the selected typed cell")
