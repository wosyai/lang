"""Exact coincident call entries under an independent pair receipt and capped ordinary paths share their live call histories."""
from itertools import product
from pathlib import Path
import subprocess
import sys
import tempfile

cli = Path(sys.argv[1]).resolve(strict=True)
manifest = """
[package]
name = "app"
default_target = "app"
source_root = "src"
[comments]
categories = []
[builders]
[runners]
[targets.app]
root = "src/main.w"
[targets.app.artifacts.main]
artifact = "RuntimeStdio"
[targets.app.artifacts.main.profiles.dev]
backend = "llvm"
output = "{output}"
builder = "never"
run_runner = "never"
[targets.app.profiles.dev]
main_artifact = "main"
"""




def source(ty,alias,refuted):
    entry="shadow" if alias else "input"
    calculation="input+1" if alias=="affine" else "input"
    expected=4 if alias=="affine" else 3
    declaration=f"{ty} shadow={calculation};" if alias else ""
    relation="!=" if refuted else "=="
    return f"""%%start
{ty}({ty},{ty}) leaf=fn(tag,value) {{if(tag<5) {{value}} else {{7}}}};
{ty}({ty},{ty}) producer=fn(tag,value) {{{ty} result=leaf(tag,value);result}};
proof bounded for producer(selector,before)->(out) where(selector<=9 && before<=20) ensures(out<=20) {{}}
unit({ty}) consumer=fn(input) {{
    core.narrow(input>=0, {{.stdout="";.stderr="LOW";.code=78;.files=[];}});
    core.narrow(input<=8, {{.stdout="";.stderr="HIGH";.code=79;.files=[];}});
    {declaration}
    {ty} returned=producer(input,{entry});
    if (input==3) {{
        core.require(returned{relation}{expected}, {{.stdout="";.stderr="DIAGONAL";.code=72;.files=[];}});
    }};
    if (input>=5) {{
        core.require(returned==7, {{.stdout="";.stderr="WRONG-CONSTANT";.code=73;.files=[];}});
    }};
}};
%%end"""


with tempfile.TemporaryDirectory(prefix="dev3-paired-theorem-diagonal") as stage:
    count=0
    for target,ty,alias,refuted,quota in product(("native","wasm-wasip1"),("u8","u16","i16"),
            (None,"copy","affine"),(False,True),((),("--max-errors","2"),("--all-errors",))):
        root=Path(stage)/str(count)
        (root/"src").mkdir(parents=True)
        (root/"wosy.toml").write_text(manifest.format(output=target))
        (root/"src/main.w").write_text(source(ty,alias,refuted))
        actual=subprocess.run([cli,"check",*quota],cwd=root,capture_output=True,timeout=20)
        assert (actual.returncode,actual.stdout,actual.stderr)==(
            72 if refuted else 0,b"",b"DIAGONAL" if refuted else b""),(target,ty,alias,refuted,quota,actual)
        assert not list((root/".wosy/outputs/check").glob("*")),actual
        count+=1
print(f"{count} paired theorem checks preserve exact equality on shared entry axes")
