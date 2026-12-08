"""Reached Boolean theorems and capped ordinary paths share their live call histories."""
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


def build_source(ty, shape, refute, prior):
    relation="!out" if refute else "out"
    leaf=f"bool({ty}) positive=fn(value) {{if(value>=0) {{true}} else {{false}}}};"
    catalog=f"proof typed for positive(entry)->(out) where(entry>=0) ensures({relation}) {{core.show({relation});}}"
    if shape=="scalar":
        body=f"""
{ty}({ty}) inside=fn(value) {{
    bool flag=positive(value);
    if(flag) {{7}} else {{4}}
}};
{ty}({ty}) outside=fn(value) {{
    {ty} inner=inside(value);
    inner
}};
"""
        startup=f"""
{ty} low=outside(-3);
{ty} high=outside(3);
{ty} higher=outside(5);
core.require(low==4, {{.stdout="";.stderr="LOW";.code=247;.files=[];}});
core.require(high==7, {{.stdout="";.stderr="HIGH";.code=248;.files=[];}});
core.require(higher==7, {{.stdout="";.stderr="HIGHER";.code=249;.files=[];}});
"""
    else:
        body=f"""
unit({ty},{ty}) worker=fn(value, expected) {{
    bool flag=positive(value);
    if(value>=0) {{ core.require(flag, {{.stdout="";.stderr="NONNEGATIVE";.code=246;.files=[];}}); }}
    else {{ core.require(!flag, {{.stdout="";.stderr="NEGATIVE";.code=246;.files=[];}}); }};
    if(flag) {{ core.require(expected==7, {{.stdout="";.stderr="WRONG";.code=247;.files=[];}}); }}
    else {{ core.require(expected==4, {{.stdout="";.stderr="WRONG";.code=247;.files=[];}}); }};
}};
unit() outside=fn {{worker(-3,4);worker(3,7);worker(5,7);}};
"""
        startup="outside();"
    failure='core.require(false, {.stdout="";.stderr="PREFIX";.code=0;.files=[];});'
    prefix=failure if prior=="module" else ''
    if prior=="sibling":
        body="unit() sibling=fn {"+failure+"};\n"+body.replace("outside=fn {worker","outside=fn {sibling();worker")
    return "\n".join(("%%start",leaf,body,catalog,prefix,startup,"%%end"))


with tempfile.TemporaryDirectory(prefix="dev3-reached-boolean-theorem") as stage:
    count=0
    for target,ty,shape,refute,prior in product(("native","wasm-wasip1"),("i8","i16","i64"),
            ("scalar","unit"),(False,True),(None,"module","sibling")):
        if prior=="sibling" and shape!="unit":
            continue
        root=Path(stage)/str(count)
        (root/"src").mkdir(parents=True)
        (root/"wosy.toml").write_text(manifest.format(output=target))
        (root/"src/main.w").write_text(build_source(ty,shape,refute,prior))
        for scope,quota in product(((),("--main-flow-only",),("--declared-package",)),
                                    ((),("--max-errors","2"),("--all-errors",))):
            actual=subprocess.run([cli,"check",*scope,*quota],cwd=root,capture_output=True,timeout=20)
            assert actual.returncode==int(refute) and not actual.stdout,(target,ty,shape,refute,prior,scope,quota,actual)
            if prior:
                assert actual.stderr.startswith(b"PREFIX"),actual
            else:
                assert b"PREFIX" not in actual.stderr,actual
            formal=2 if quota==("--all-errors",) else ((2 if quota else 1)-int(bool(prior)))
            assert actual.stderr.count(b"proof obligation failed")==int(refute)*formal,actual
            if formal and refute:
                assert b"applicable call" in actual.stderr,actual
            else:
                assert actual.stderr==(b"PREFIX" if prior else b""),actual
            assert not list((root/".wosy/outputs/check").glob("*")),actual
            count+=1
print(f"{count} reached Bool theorem checks preserve authored prefixes and formal verdicts")
