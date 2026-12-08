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
    boolean = kind in ("bool-true", "bool-false")
    tag_type = "bool" if boolean else "i8"
    if boolean:
        guard = "sel" if kind == "bool-true" else "!sel"
        proof = f"proof keep for leaf(sel, before)->(out) where({guard}) ensures(out==core.old(before)) {{}}\n"
        proof += f"proof bounded for wrapper(sel, before)->(out) where({guard}) ensures(out<=42) {{}}\n"
    elif kind == "entry":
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
    test = "tag" if boolean else "tag>0"
    if boolean:
        branch, otherwise = "42", "if(before==300) {9} else {before}"
        if kind == "bool-true":
            chosen = f"wrapper(true,{taken})"
        else:
            chosen = f"wrapper(false,{300 if refute else 9})"
        calls = f"i16 chosen={chosen};"
    return f"""%%start
i16({tag_type},i16) leaf=fn(tag,before) {{if({test}) {{{branch}}} else {{{otherwise}}}}};
i16({tag_type},i16) wrapper=fn(tag,before) {{i16 r=leaf(tag,before);r}};
{proof}
{prefix}
{calls}
%%end"""


with tempfile.TemporaryDirectory(prefix="dev3-stacked-integer-theorem") as stage:
    count=0
    for target,kind,refute,prior in product(("native","wasm-wasip1"),
            ("entry","bound","bool-true","bool-false"),(False,True),(False,True)):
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
    # The exact startup observer must not replace the package's symbolic
    # return-partition analysis when an independent callable consumes it.
    for target,refute,quota in product(("native","wasm-wasip1"),(False,True),
            ((),("--max-errors","2"),("--all-errors",))):
        relation="!=" if refute else "=="
        program=f"""%%start
i16(i16,i16) leaf=fn(tag,value) {{if (tag<0) {{}}; -1-value}};
i16(i16,i16) producer=fn(tag,value) {{i16 result=leaf(tag,value);result}};
proof bounded for producer(selector,before)->(out) where(selector>=0 && before>=10) ensures(out<=-11) {{}}
unit(i16,i16) consumer=fn(tag,value) {{
    core.narrow(tag>=0, {{.stdout="";.stderr="TAG";.code=46;.files=[];}});
    core.narrow(value>=10, {{.stdout="";.stderr="VALUE";.code=47;.files=[];}});
    i16 observed=producer(tag,value);
    i16 fixed=producer(tag,12);
    i16 selected=producer(1,value);
    core.require(fixed==-13, {{.stdout="";.stderr="FIXED";.code=65;.files=[];}});
    if (value==12) {{
        core.require(observed{relation}-13, {{.stdout="";.stderr="AFFINE";.code=48;.files=[];}});
        core.require(selected==-13, {{.stdout="";.stderr="SELECTED";.code=66;.files=[];}});
    }};
}};
%%end"""
        root=Path(stage)/f"symbolic-{count}"
        (root/"src").mkdir(parents=True)
        (root/"wosy.toml").write_text(manifest.format(output=target))
        (root/"src/main.w").write_text(program)
        actual=subprocess.run([cli,"check",*quota],cwd=root,capture_output=True,timeout=20)
        assert (actual.returncode,actual.stdout,actual.stderr)==(
            48 if refute else 0,b"",b"AFFINE" if refute else b""),(target,refute,quota,actual)
        count+=1

print(f"{count} stacked integer theorem checks preserve entry facts and bounded reports")
