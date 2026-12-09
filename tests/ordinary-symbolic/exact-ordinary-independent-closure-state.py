"""An independent closure invocation observes the whole input domain without guessing."""
from itertools import product
import json
from pathlib import Path
import subprocess
import sys
import tempfile

cli=Path(sys.argv[1]).resolve(strict=True)
manifest=Path(__file__).with_name("exact-local-array-cells-quota.py").read_text().split('manifest = """',1)[1].split('"""',1)[0]
valid='{.stdout="";.stderr="CAPTURE-RELATION";.code=79;.files=[];}'
counter='{.stdout="";.stderr="CAPTURE-RESULT";.code=80;.files=[{.path="closure.json";.state=result;}];}'
count=0
for target,relation,negated,scope,quota in product(
    ("native","wasm-wasip1"),("capture","two-independent"),(False,True),
    ((),("--main-flow-only",),("--declared-package",)),((),("--max-errors","2"),("--all-errors",)),
):
    op="!=" if negated else "=="
    params="i8" if relation=="capture" else "i8,i8"
    names="n" if relation=="capture" else "n, input"
    arg="4" if relation=="capture" else "input"
    room="n==7" if relation=="capture" else "n==7 && input==4"
    assert_relation=(
        f"core.require(result==n,{valid});" if relation=="capture" else
        f"if(input==4){{core.require(result==n,{valid});}};"
        f"if(input!=4){{core.require(result==input,{valid});}};"
    )
    with tempfile.TemporaryDirectory(prefix="dev3-independent-closure-") as directory:
        root=Path(directory)
        (root/"src").mkdir()
        (root/"wosy.toml").write_text(manifest.format(output=target))
        (root/"src/main.w").write_text(f"""%%start
unit({params}) observe=fn({names}){{
    i8(i8) closure=fn(v){{if(v==4){{n}}else{{v}}}};
    i8 result=closure({arg});
    {assert_relation}
    if({room}){{core.require(result{op}7,{counter});}};
}};
%%end""")
        r=subprocess.run([cli,"check",*scope,*quota],cwd=root,capture_output=True,timeout=20)
        failed=negated and scope!=("--main-flow-only",)
        expected=(80,b"",b"CAPTURE-RESULT") if failed else (0,b"",b"")
        assert (r.returncode,r.stdout,r.stderr)==expected,(target,relation,negated,scope,quota,r)
        got=root/".wosy/outputs/check/closure.json"
        assert got.is_file()==failed,r
        if failed:
            assert json.loads(got.read_text())=={"type":{"kind":"i8"},"value":7},r
        assert not list(root.rglob("artifact-manifest.json"))
        count+=1
print(f"{count} independent closures transport the exact original capture and selection")
