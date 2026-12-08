"""Guarded theorem and actual unary return coverage and capped ordinary paths share their live call histories."""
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




def source(ty, refutation, consumer):
    requirement = "value==7" if refutation!="actual" else "value<=3"
    inside_bound = "out<=2" if refutation=="proof" else "out<=3"
    runtime = (
        f"""{ty} value=producer(11);
        core.require({requirement}, {{.stdout="";.stderr="ACTUAL";.code=71;.files=[];}});"""
        if consumer=="actual" else
        f"""unit({ty}) independently=fn(input) {{
          core.narrow(input>=1, {{.stdout="";.stderr="FIRST";.code=78;.files=[];}});
          core.narrow(input<=20, {{.stdout="";.stderr="SECOND";.code=79;.files=[];}});
          {ty} value=producer(input);
          if(input>=10) {{
            core.require({requirement}, {{.stdout="";.stderr="SYMBOLIC";.code=72;.files=[];}});
          }};
        }};"""
    )
    entry = f"{ty} hint=producer(3);" if refutation=="proof" else ""
    return f"""%%start
{ty}({ty}) leaf=fn(input) {{if(input<5) {{input}} else {{7}}}};
{ty}({ty}) producer=fn(input) {{{ty} result=leaf(input);result}};
proof bound for producer(entry)->(out) where(entry>=1 && entry<=3) ensures({inside_bound}) {{}}
{entry}
{runtime}
%%end"""


with tempfile.TemporaryDirectory(prefix="dev3-guarded-unary-return") as stage:
    count=0
    for target,ty,consumer,refutation,quota in product(("native","wasm-wasip1"),("u8","u16","i32"),
            ("actual","symbolic"),("none","actual","proof"),((),("--max-errors","2"),("--all-errors",))):
        if consumer=="symbolic" and refutation=="proof":
            continue
        root=Path(stage)/str(count)
        (root/"src").mkdir(parents=True)
        (root/"wosy.toml").write_text(manifest.format(output=target))
        (root/"src/main.w").write_text(source(ty,refutation,consumer))
        actual=subprocess.run([cli,"check",*quota],cwd=root,capture_output=True,timeout=20)
        expected=1 if refutation=="proof" else (71 if consumer=="actual" else 72) if refutation=="actual" else 0
        assert actual.returncode==expected and not actual.stdout,(target,ty,consumer,refutation,quota,actual)
        if refutation=="proof":
            assert b"proof obligation failed" in actual.stderr,actual
        elif refutation=="actual":
            assert actual.stderr==(b"ACTUAL" if consumer=="actual" else b"SYMBOLIC"),actual
        else:
            assert not actual.stderr,actual
        assert not list((root/".wosy/outputs/check").glob("*")),actual
        count+=1
print(f"{count} guarded unary checks distinguish proved bounds from actual returns")
