"""Stacked integer theorem activations and capped ordinary paths share their live call histories."""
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




def source(kind, refute, prior):
    prefix = 'core.require(false, {.stdout="";.stderr="PREFIX";.code=0;.files=[];});' if prior else ""
    leaf = "<" if refute else "<="
    taken = "300" if refute else "42"
    if kind == "entry":
        proof = """
proof keep for leaf(sel, before)->(out) where(sel>0) ensures(out==core.old(before)) {}
proof bounded for wrapper(sel, before)->(out) where(sel>0) ensures(out<=42) {}
"""
    else:
        proof = f"""
proof bounded for wrapper(sel, before)->(out) where(sel<=4 && before<=8) ensures(out{leaf}7) {{}}
"""
    branch = "42" if kind == "entry" else "before"
    otherwise = "if(before==300) {9} else {before}" if kind=="entry" else "7"
    calls = f"i16 ignored=wrapper(-1,300); i16 chosen=wrapper(1,{taken});" if kind=="entry" else "i16 chosen=wrapper(0,3);"
    return f"""%%start
i16(i8,i16) leaf=fn(tag,before) {{if(tag>0) {{{branch}}} else {{{otherwise}}}}};
i16(i8,i16) wrapper=fn(tag,before) {{i16 r=leaf(tag,before);r}};
{proof}
{prefix}
{calls}
%%end"""


with tempfile.TemporaryDirectory(prefix="dev3-stacked-integer-theorem") as stage:
    count=0
    for target,kind,refute,prior in product(("native","wasm-wasip1"),
            ("entry","bound"),(False,True),(False,True)):
        root=Path(stage)/str(count)
        (root/"src").mkdir(parents=True)
        (root/"wosy.toml").write_text(manifest.format(output=target))
        (root/"src/main.w").write_text(source(kind,refute,prior))
        for scope,quota in product(((),("--main-flow-only",),("--declared-package",)),
                                    ((),("--max-errors","2"),("--all-errors",))):
            actual=subprocess.run([cli,"check",*scope,*quota],cwd=root,capture_output=True,timeout=20)
            assert actual.returncode==int(refute) and not actual.stdout,(target,kind,refute,prior,scope,quota,actual)
            assert actual.stderr.startswith(b"PREFIX")==prior,actual
            assert actual.stderr.count(b"proof obligation failed")==int(refute and (not prior or bool(quota))),actual
            assert not list((root/".wosy/outputs/check").glob("*")),actual
            count+=1
print(f"{count} stacked integer theorem checks preserve entry facts and bounded reports")
