"""Follow typed Bool and array returns without asserting a shallow stack limit."""
from itertools import product
from pathlib import Path
import subprocess
import sys
import tempfile

cli = Path(sys.argv[1]).resolve(strict=True)
manifest = Path(__file__).with_name("exact-local-array-cells-quota.py").read_text().split('manifest = """',1)[1].split('"""',1)[0]
report = '{.stdout="";.stderr="SHAPE";.code=74;.files=[];}'
first = '{.stdout="";.stderr="FIRST-CELL";.code=75;.files=[];}'
counts = {"bool": 0, "fixed-array": 0}
for target, kind, depth, flipped, scope, quota in product(
    ("native", "wasm-wasip1"), ("bool", "fixed-array"), (1, 4, 65), (False, True),
    ((), ("--main-flow-only",), ("--declared-package",)),
    ((), ("--max-errors", "2"), ("--all-errors",)),
):
    names = ["f"+chr(97+i//26)+chr(97+i%26) for i in range(depth)]
    if kind == "bool":
        declarations = ["bool(i8) faa = fn(n) { if (n == 7) {true} else {false} };"]
        declarations.extend(f"bool(i8) {a} = fn(n) {{ bool out={b}(n); out }};" for a,b in zip(names[1:], names))
        directive = f"bool result={names[-1]}(7); core.require({'!' if flipped else ''}result,{report});"
    else:
        declarations = ["i8[2](i8) faa = fn(n) { [n,9] };"]
        declarations.extend(f"i8[2](i8) {a} = fn(n) {{ i8[2] out={b}(n); out }};" for a,b in zip(names[1:], names))
        op = "!=" if flipped else "=="
        directive = f"i8[2] result={names[-1]}(7); i8 left=result[0]; i8 cell=result[1]; core.require(left==7,{first}); core.require(cell{op}9,{report});"
    with tempfile.TemporaryDirectory(prefix="dev3-ordinary-result-depth-") as directory:
        root = Path(directory)
        (root/"src").mkdir()
        (root/"wosy.toml").write_text(manifest.format(output=target))
        (root/"src/main.w").write_text("%%start\n"+"\n".join(declarations+[directive])+"\n%%end")
        r = subprocess.run([cli,"check",*scope,*quota],cwd=root,capture_output=True,timeout=25)
        assert (r.returncode,r.stdout,r.stderr) == ((74,b"",b"SHAPE") if flipped else (0,b"",b"")), (
            target,kind,depth,flipped,scope,quota,r)
        assert not list(root.rglob("artifact-manifest.json")), r
        counts[kind] += 1
print(counts)
