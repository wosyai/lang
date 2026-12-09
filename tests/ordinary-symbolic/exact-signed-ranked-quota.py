"""Original typed fixed arguments and ranked Unit startup preserve authored diagnostic prefixes."""
from itertools import product
from pathlib import Path
import subprocess
import sys
import tempfile
cli=Path(sys.argv[1]).resolve(strict=True)
manifest=Path(__file__).with_name("exact-independent-bound-bool-quota.py").read_text().split('manifest = """',1)[1].split('"""',1)[0]
def report(code,message,observe=""):
    files=(' [{.path="state.json";.state='+observe+';}]') if observe else "[]"
    return '{.stdout="";.stderr="'+message+'";.code='+str(code)+';.files='+files+';}'

def sources(case, incoming):
    if case.startswith("comparison"):
        literal,ceiling = (-1,-3) if case=="comparison-negative" else (0,-2) if case=="comparison-zero" else (3,1)
        need=literal-1 if incoming else ceiling
        return (f"""
 bool(i8,i8) admitted=fn(entry,limit) {{ if(entry<limit) {{true}} else {{false}} }};
 unit(i8) verify=fn(entry) {{
   bool result=admitted(entry,{literal});
   if(result) {{core.require(entry<={need},{report(132,"SIGNED")});}};
 }};
""", (0,b"") if incoming else (132,b"SIGNED"), None)
    initial=incoming+1
    return (f"""
 u8(u8) descend=fn(value) {{ if(value>0) {{
   u8 result=descend(value-1);
   core.require(result==7,{report(180,"WRONG-CHILD")});
   core.require(value>={initial+1},{report(181,"FRAME")});
   result
 }} else {{
   core.require(value!=0,{report(182,"BASE")});
   7
 }} }};
 unit() initialize=fn {{
   u8 final=descend({initial});
   core.require(final==7,{report(183,"WRONG-RETURN")});
   core.require(final!=7,{report(184,"FINAL","final")});
 }};
 initialize();
""", (182,b"BASE"+b"FRAME"*initial+b"FINAL"), b'{"type":{"kind":"u8"},"value":7}\n')

for target,case,shape,quota in product(
    ("native","wasm-wasip1"),("comparison-negative","comparison-zero","comparison-positive","ranked"),
    (False,True),((),("--max-errors","2"),("--all-errors",)),
):
    source,expected,witness=sources(case,shape)
    if case=="ranked":
        expected=(expected[0],b"BASE" if not quota else b"BASEFRAME" if quota[0]=="--max-errors" else expected[1])
        witness=witness if quota==("--all-errors",) else None
    with tempfile.TemporaryDirectory(prefix="dev3-exact-ranked-argument-") as work:
        root=Path(work);(root/"src").mkdir()
        (root/"src/main.w").write_text("%%start\n"+source+"\n%%end\n")
        (root/"wosy.toml").write_text(manifest.format(output=target))
        result=subprocess.run([cli,"check",*quota],cwd=root,capture_output=True,timeout=20)
        assert (result.returncode,result.stderr)==expected and result.stdout==b"", (target,case,shape,quota,result)
        files=list(root.rglob("state.json"))
        assert len(files)==int(witness is not None), (target,case,shape,quota,files)
        if witness is not None:
            assert files[0].read_bytes()==witness, (target,case,shape,quota,files[0].read_bytes())

print("48 exact signed and ranked paths preserve all requested report prefixes")
