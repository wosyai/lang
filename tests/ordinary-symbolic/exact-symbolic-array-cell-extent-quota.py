"""The stored allocation extent guards each retained ordinary cell, not a flat memory model."""
from itertools import product
from pathlib import Path
import subprocess
import sys
import tempfile
cli=Path(sys.argv[1]).resolve(strict=True)
manifest=Path(__file__).with_name("exact-local-array-cells-quota.py").read_text().split('manifest = """',1)[1].split('"""',1)[0]

def report(code,label,value=None):
    files="[]" if value is None else '[{.path="value.json";.state='+value+';}]'
    return '{.stdout="";.stderr="'+label+'";.code='+str(code)+';.files='+files+';}'

for target, relation, refute, run, scope, quota in product(
    ("native","wasm-wasip1"),("direct","affine"),(False,True),("","inspect(6);"),
    ((),("--main-flow-only",),("--declared-package",)),((),("--max-errors","2"),("--all-errors",)),
):
    allocation="entry+1" if relation=="affine" else "entry"
    compare="extent>entry" if relation=="affine" else "extent==entry"
    wanted=4 if refute else 5
    code=77 if refute and (run or scope!=("--main-flow-only",)) else 0
    with tempfile.TemporaryDirectory(prefix="dev3-dynamic-array-cells-") as d:
        root=Path(d);(root/"src").mkdir()
        (root/"src/main.w").write_text(f"""%%start
            unit(u64) inspect=fn(entry) {{
                core.narrow(entry>=2,{report(71,"LOW")});
                core.narrow(entry<=100,{report(72,"HIGH")});
                i8[{allocation}] table;
                u64 extent=core.array_len(&table);
                table[1]=5;
                i8 value=table[1];
                core.require({compare},{report(75,"WRONG-LENGTH")});
                core.require(value=={wanted},{report(77,"SELECTED","value")});
            }};
            {run}
        %%end""")
        (root/"wosy.toml").write_text(manifest.format(output=target))
        result=subprocess.run([cli,"check",*scope,*quota],cwd=root,capture_output=True,timeout=20)
        assert (result.returncode,result.stdout,result.stderr)==(code,b"",b"SELECTED" if code else b""),(target,relation,refute,run,scope,quota,result)
        files=list(root.rglob("value.json"))
        assert len(files)==int(bool(code)), (target,relation,refute,run,scope,quota,files)
        if code:
            assert files[0].read_bytes()==b'{"type":{"kind":"i8"},"value":5}\n', files[0].read_bytes()
print("144 ordinary array cell cases preserve typed symbolic extents and verified selected values")
