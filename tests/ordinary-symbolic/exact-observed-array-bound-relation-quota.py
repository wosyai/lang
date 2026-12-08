"""Recognize authenticated i < original extent although both unsigned ranges overlap."""
from itertools import product
from pathlib import Path
import subprocess
import sys
import tempfile

cli=Path(sys.argv[1]).resolve(strict=True)
manifest=Path(__file__).with_name("exact-local-array-cells-quota.py").read_text().split('manifest = """',1)[1].split('"""',1)[0]

def out(code,text,state=""):
    files='[{.path="selected.json";.state='+state+';}]' if state else "[]"
    return '{.stdout="";.stderr="'+text+'";.code='+str(code)+';.files='+files+';}'

for target,extent_name,refute,root_entry,scope,quota in product(
    ("native","wasm-wasip1"),("length","observed"),(False,True),("","inspect(99,98);"),
    ((),("--main-flow-only",),("--declared-package",)),((),("--max-errors","2"),("--all-errors",)),
):
    fails=refute and (root_entry or scope!=("--main-flow-only",))
    require=4 if refute else 5
    with tempfile.TemporaryDirectory(prefix="dev3-correlated-observed-array-") as t:
        root=Path(t); (root/"src").mkdir()
        (root/"wosy.toml").write_text(manifest.format(output=target))
        (root/"src/main.w").write_text(f"""%%start
            unit(u64,u64) inspect=fn(length,i) {{
                core.narrow(length>0,{out(74,"EMPTY")});
                i8[length] table;
                {"u64 observed=core.array_len(&table);" if extent_name=="observed" else ""}
                core.narrow(i<{extent_name},{out(75,"BOUND")});
                table[i]=5;
                i8 selected=table[i];
                core.require(selected=={require},{out(85,"SELECTED","selected")});
            }};
            {root_entry}
        %%end""")
        actual=subprocess.run([cli,"check",*scope,*quota],cwd=root,capture_output=True,timeout=20)
        expected=(85,b"",b"SELECTED") if fails else (0,b"",b"")
        assert (actual.returncode,actual.stdout,actual.stderr)==expected,(target,extent_name,refute,root_entry,scope,quota,actual)
        files=list(root.rglob("selected.json")); assert len(files)==int(bool(fails))
        if fails:assert files[0].read_bytes()==b'{"type":{"kind":"i8"},"value":5}\n'
print("144 checked symbolic indices are below the original allocated extent despite overlapping unsigned domains")
