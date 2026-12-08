"""Callable values carry their authenticated scalar capture, not signature identity."""
from itertools import product
import json
from pathlib import Path
import subprocess
import sys
import tempfile

cli=Path(sys.argv[1]).resolve(strict=True)
manifest=Path(__file__).with_name("exact-local-array-cells-quota.py").read_text().split('manifest = """',1)[1].split('"""',1)[0]
def report(code, label, state=None):
    file = f'[{{.path="capture.json";.state={state};}}]' if state else "[]"
    return f'{{.stdout="";.stderr="{label}";.code={code};.files={file};}}'

def content(_name, failed):
    op="!=" if failed else "=="
    proof=report(78,"CAPTURE","result")
    return f'''unit(i8) observe=fn(n){{
        i8(i8) local=fn(v){{if(v==4){{n}}else{{v}}}};
        i8 result=local(4);
        if(n==7){{core.require(result{op}7,{proof});}};
    }};
    observe(7);'''

count=0
for target,name,failed,scope,quota in product(
    ("native","wasm-wasip1"),("immediate",),(False,True),
    ((),("--main-flow-only",),("--declared-package",)),((),("--max-errors","2"),("--all-errors",)),
):
    with tempfile.TemporaryDirectory(prefix="dev3-ordinary-closure-state-") as directory:
        root=Path(directory); (root/"src").mkdir()
        (root/"wosy.toml").write_text(manifest.format(output=target))
        (root/"src/main.w").write_text("%%start\n"+content(name,failed)+"\n%%end")
        result=subprocess.run([cli,"check",*scope,*quota],cwd=root,capture_output=True,timeout=20)
        expected=(78,b"",b"CAPTURE") if failed else (0,b"",b"")
        assert (result.returncode,result.stdout,result.stderr)==expected,(target,name,scope,quota,result)
        state=root/".wosy/outputs/check/capture.json"
        assert state.is_file()==failed
        if failed:
            assert json.loads(state.read_text())=={"type":{"kind":"i8"},"value":7},result
        assert not list(root.rglob("artifact-manifest.json"))
        count+=1
print(f"{count} ordinary capture checks preserve activation and original declaration identity")
