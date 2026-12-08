"""Ordinary checker observes cells only at typed coordinates, not at all allocated indices."""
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

def body(mode,refute):
    value=4 if refute else 5
    result=f'core.require(selected=={value},{out(85,"SELECTED","selected")});'
    if mode=="same":
        return (f"i8 prior=table[i];core.require(prior>=-128,{out(78,'PRIOR')});"
                f"table[i]=5;i8 selected=table[i];{result}")
    if mode=="stable":
        return (f"i8 old=table[i];i8 again=table[i];"
                f"core.require(old==again,{out(79,'CHANGED')});"
                f"table[i]=5;i8 selected=table[i];{result}")
    if mode=="mixed":
        return (f"core.narrow(i==0,{out(81,'OTHER')});"
                f"table[i]=5;i8 selected=table[0];{result}")
    return (f"core.narrow(i!=j,{out(81,'SAME')});"
            f"table[i]=5;table[j]=7;i8 selected=table[i];{result}")

for (target,extent,mode,refute,scope,quota) in product(
    ("native","wasm-wasip1"),("100000","count"),("same","stable","mixed","distinct"),
    (False,True),((),("--main-flow-only",),("--declared-package",)),((),("--max-errors","2"),("--all-errors",)),
):
    fails=refute and scope!=("--main-flow-only",)
    with tempfile.TemporaryDirectory(prefix="dev3-observed-array-cells-") as t:
        root=Path(t); (root/"src").mkdir()
        (root/"wosy.toml").write_text(manifest.format(output=target))
        (root/"src/main.w").write_text(f"""%%start
            unit(u64,u64,u64) inspect=fn(count,i,j) {{
                core.narrow(count>=100000,{out(70,"LOW")});
                core.narrow(i<99999,{out(71,"I")});
                core.narrow(j<99999,{out(72,"J")});
                i8[{extent}] table;
                {body(mode,refute)}
            }};
        %%end""")
        actual=subprocess.run([cli,"check",*scope,*quota],cwd=root,capture_output=True,timeout=20)
        expected=(85,b"",b"SELECTED") if fails else (0,b"",b"")
        assert (actual.returncode,actual.stdout,actual.stderr)==expected,(target,extent,mode,refute,scope,quota,actual)
        files=list(root.rglob("selected.json"))
        assert len(files)==int(bool(fails)),(target,extent,mode,refute,scope,quota,files)
        if fails:assert files[0].read_bytes()==b'{"type":{"kind":"i8"},"value":5}\n',files[0].read_bytes()
print("288 ordinary sparse-array checks preserve stable values by observation identity")
