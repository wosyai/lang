"""A typed lexical index selects exactly one authored value cell in each state."""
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

def fixture(mode,refute):
    after=4 if refute else 5
    if mode=="snapshot":
        return (f"i8 prior=table[index];table[index]=5;i8 selected=table[index];"
                f"core.require(prior!=5,{out(83,'STALE-READ')});"
                f"core.require(selected=={after},{out(85,'SELECTED','selected')});")
    if mode=="untouched":
        return (f"table[index]=5;i8 left=table[0];i8 right=table[1];"
                f"if(index==0){{core.require(right==7,{out(83,'RIGHT')});}}"
                f"else{{core.require(left==3,{out(84,'LEFT')});}};"
                f"i8 selected=table[index];core.require(selected=={after},{out(85,'SELECTED')});")
    return (f"table[index]=5;i8 selected=table[index];"
            f"core.require(selected=={after},{out(85,'SELECTED','selected')});")

for target,mode,refute,root_entry,scope,quota in product(
    ("native","wasm-wasip1"),("same-index","snapshot","untouched"),(False,True),
    ("","inspect(0);","inspect(1);"),((),("--main-flow-only",),("--declared-package",)),
    ((),("--max-errors","2"),("--all-errors",)),
):
    fails=refute and (root_entry or scope!=("--main-flow-only",))
    with tempfile.TemporaryDirectory(prefix="dev3-fixed-symbolic-index-") as t:
        root=Path(t);(root/"src").mkdir()
        (root/"wosy.toml").write_text(manifest.format(output=target))
        (root/"src/main.w").write_text(f"""%%start
            unit(u64) inspect=fn(index) {{
                core.narrow(index<=1,{out(82,"OUTSIDE")});
                i8[2] table=[3,7];
                {fixture(mode,refute)}
            }};
            {root_entry}
        %%end""")
        actual=subprocess.run([cli,"check",*scope,*quota],cwd=root,capture_output=True,timeout=20)
        # Actual if/else paths remain distinct reports; the internal cell split does not.
        reports=2 if mode=="untouched" and not root_entry and quota else 1
        expected=(85,b"",b"SELECTED"*reports) if fails else (0,b"",b"")
        assert (actual.returncode,actual.stdout,actual.stderr)==expected,(target,mode,refute,root_entry,scope,quota,actual)
        files=list(root.rglob("selected.json"))
        witness=fails and mode!="untouched"
        assert len(files)==int(bool(witness)),(target,mode,refute,root_entry,scope,quota,files)
        if witness:assert files[0].read_bytes()==b'{"type":{"kind":"i8"},"value":5}\n',files[0].read_bytes()
print("324 typed fixed-array lexical index checks preserve selected writes and untouched cells")
