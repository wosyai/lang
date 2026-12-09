"""Each reached call updates the original lexical scalar without changing a saved result."""
from itertools import product
import json
from pathlib import Path
import subprocess
import sys
import tempfile

cli = Path(sys.argv[1]).resolve(strict=True)
manifest = Path(__file__).with_name("exact-local-array-cells-quota.py").read_text().split('manifest = """', 1)[1].split('"""', 1)[0]
positive='{.stdout="";.stderr="CAPTURE-STATE";.code=77;.files=[];}'
negative='{.stdout="";.stderr="CAPTURE-AFTER";.code=81;.files=[{.path="cell.json";.state=cell;},{.path="saved.json";.state=first;}];}'
count = 0
for target,reached,fail,scope,quota in product(
    ("native","wasm-wasip1"), (False,True), (False,True),
    ((),("--main-flow-only",),("--declared-package",)), ((),("--max-errors","2"),("--all-errors",)),
):
    start = "audit(2);" if reached else ""
    relation = "!=" if fail else "=="
    with tempfile.TemporaryDirectory(prefix="dev3-writable-closure-") as directory:
        root = Path(directory)
        (root/"src").mkdir()
        (root/"wosy.toml").write_text(manifest.format(output=target))
        (root/"src/main.w").write_text(f"""%%start
unit(i8) audit=fn(seed){{
    i8 cell=seed;
    i8(i8) write=fn(v){{cell=v; cell}};
    i8 first=write(7);
    i8 before=cell;
    i8 second=write(8);
    core.require(first==7,{positive});
    core.require(before==7,{positive});
    core.require(second==8,{positive});
    core.require(cell{relation}8,{negative});
}};
{start}
%%end""")
        result = subprocess.run([cli,"check",*scope,*quota],cwd=root,capture_output=True,timeout=20)
        reports = fail and (reached or scope!=("--main-flow-only",))
        expected = (81,b"",b"CAPTURE-AFTER") if reports else (0,b"",b"")
        assert (result.returncode,result.stdout,result.stderr)==expected,(target,reached,fail,scope,quota,result)
        for file,exact in (("cell.json",8),("saved.json",7)):
            got=root/".wosy/outputs/check"/file
            assert got.is_file()==reports,result
            if reports:
                assert json.loads(got.read_text())=={"type":{"kind":"i8"},"value":exact},result
        assert not list(root.rglob("artifact-manifest.json"))
        count+=1
print(f"{count} mutable lexical closure checks preserve the exact write and earlier result")

for target,reached,fail,scope,quota in product(
    ("native","wasm-wasip1"), (False,True), (False,True),
    ((),("--main-flow-only",),("--declared-package",)), ((),("--max-errors","2"),("--all-errors",)),
):
    start = "audit(7);" if reached else ""
    relation = "!=" if fail else "=="
    with tempfile.TemporaryDirectory(prefix="dev3-shared-closure-capture-") as directory:
        root = Path(directory)
        (root/"src").mkdir()
        (root/"wosy.toml").write_text(manifest.format(output=target))
        (root/"src/main.w").write_text(f"""%%start
unit(i8) audit=fn(seed){{
    i8 cell=0;
    i8(i8) write=fn(v){{cell=v; cell}};
    i8(i8) read=fn(v){{if(v==0){{cell}}else{{v}}}};
    i8 first=write(seed);
    i8 before=read(0);
    i8 second=write(8);
    i8 after=read(0);
    core.require(first==seed,{positive});
    core.require(before==seed,{positive});
    core.require(second==8,{positive});
    core.require(after==8,{positive});
    if(seed==7){{core.require(cell{relation}8,{negative});}};
}};
{start}
%%end""")
        result = subprocess.run([cli,"check",*scope,*quota],cwd=root,capture_output=True,timeout=20)
        reports = fail and (reached or scope!=("--main-flow-only",))
        expected = (81,b"",b"CAPTURE-AFTER") if reports else (0,b"",b"")
        assert (result.returncode,result.stdout,result.stderr)==expected,(target,reached,fail,scope,quota,result)
        for file,exact in (("cell.json",8),("saved.json",7)):
            got=root/".wosy/outputs/check"/file
            assert got.is_file()==reports,result
            if reports:
                assert json.loads(got.read_text())=={"type":{"kind":"i8"},"value":exact},result
        assert not list(root.rglob("artifact-manifest.json"))
        count+=1
print(f"{count} writable/shared closure checks include an exact arbitrary original argument")
