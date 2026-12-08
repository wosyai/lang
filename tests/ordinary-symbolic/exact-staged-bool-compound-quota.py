"""A staged typed Bool fact feeds ordinary conjunctions without changing result quotas."""
from itertools import product
from pathlib import Path
import subprocess
import sys
import tempfile
cli=Path(sys.argv[1]).resolve(strict=True)
manifest=Path(__file__).with_name("exact-local-array-cells-quota.py").read_text().split('manifest = """',1)[1].split('"""',1)[0]
for target,ty,order,refute,scope,quota in product(
    ("native","wasm-wasip1"),("i8","u16","i64"),("bool-first","number-first"),
    (False,True),((),("--main-flow-only",),("--declared-package",)),
    ((),("--max-errors","2"),("--all-errors",)),
):
    low=3 if refute else 2
    condition=f"enabled && number>{low}" if order=="bool-first" else f"number>{low} && enabled"
    bad=refute and scope!=("--main-flow-only",)
    with tempfile.TemporaryDirectory(prefix="dev3-staged-compound-") as d:
        root=Path(d);(root/"src").mkdir()
        (root/"src/main.w").write_text(f"""%%start
            bool(bool,{ty}) choose=fn(enabled,number) {{
                if(enabled) {{if(number>2) {{true}} else {{false}}}} else {{false}}
            }};
            unit(bool,{ty}) inspect=fn(enabled,number) {{
                bool selected=choose(enabled,number);
                core.narrow(selected,{{.stdout="";.stderr="CUT";.code=83;.files=[];}});
                core.require({condition},{{.stdout="";.stderr="COMPOUND";.code=84;
                    .files=[{{.path="selected.json";.state=number;}}];}});
            }};
        %%end""")
        (root/"wosy.toml").write_text(manifest.format(output=target))
        actual=subprocess.run([cli,"check",*scope,*quota],cwd=root,capture_output=True,timeout=20)
        expected=(84,b"",b"COMPOUND") if bad else (0,b"",b"")
        assert (actual.returncode,actual.stdout,actual.stderr)==expected,(target,ty,order,refute,scope,quota,actual)
        files=list(root.rglob("selected.json"))
        assert len(files)==int(bad),(target,ty,order,refute,scope,quota,files)
        if bad:
            assert files[0].read_bytes()==('{"type":{"kind":"'+ty+'"},"value":3}\n').encode(),files[0].read_bytes()
print("216 staged Boolean compound requirements retain typed continuations and report quotas")
