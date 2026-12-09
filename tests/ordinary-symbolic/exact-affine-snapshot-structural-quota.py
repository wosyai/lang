"""Distinct authored branches remain distinct after saving an affine snapshot."""
from itertools import product
from pathlib import Path
import subprocess
import sys
import tempfile

cli=Path(sys.argv[1]).resolve(strict=True)
manifest=Path(__file__).with_name("exact-local-array-cells-quota.py").read_text().split('manifest = """',1)[1].split('"""',1)[0]

def out(code,text,state=""):
    files='[{.path="snapshot.json";.state='+state+';}]' if state else "[]"
    return '{.stdout="";.stderr="'+text+'";.code='+str(code)+';.files='+files+';}'

for target,select_file,entry,scope,quota in product(
    ("native","wasm-wasip1"),(False,True),("", "inspect(1);", "inspect(3);"),
    ((),("--main-flow-only",),("--declared-package",)),((),("--max-errors","2"),("--all-errors",)),
):
    routes=1 if entry else (0 if scope==("--main-flow-only",) else 2 if quota else 1)
    duplicate=routes>1 and select_file
    with tempfile.TemporaryDirectory(prefix="dev3-affine-snapshot-paths-") as t:
        root=Path(t);(root/"src").mkdir()
        (root/"wosy.toml").write_text(manifest.format(output=target))
        (root/"src/main.w").write_text(f"""%%start
            struct Snapshot {{i8 raised;i8 reflected;i8 plain;}}
            unit(i8) inspect=fn(value) {{
                core.narrow(value==1||value==3,{out(70,"FILTER")});
                Snapshot snapshot={{.raised=value+2;.reflected=7-value;.plain=value;}};
                if(value==1){{i8 read=snapshot.raised;core.require(read==3,{out(78,"READ")});}};
                value=7;
                core.require(value!=7,{out(79,"SNAPSHOT","snapshot" if select_file else "")});
            }};
            {entry}
        %%end""")
        actual=subprocess.run([cli,"check",*scope,*quota],cwd=root,capture_output=True,timeout=20)
        if duplicate:
            assert actual.returncode==2 and b"unsupported output" in actual.stderr and not actual.stdout,(target,scope,quota,actual)
        else:
            expected=(79,b"",b"SNAPSHOT"*routes) if routes else (0,b"",b"")
            assert (actual.returncode,actual.stdout,actual.stderr)==expected,(target,scope,quota,actual)
        artifacts=list(root.rglob("snapshot.json"))
        assert len(artifacts)==int(select_file and routes==1),(target,scope,quota,artifacts)
        if artifacts:
            expected_value=3 if entry=="inspect(3);" else 1
            assert ('"plain":{"type":{"kind":"i8"},"value":'+str(expected_value)+'}').encode() in artifacts[0].read_bytes(),artifacts[0].read_bytes()
print("108 authored snapshot cases retain structural paths and reject conflicting published filenames")
