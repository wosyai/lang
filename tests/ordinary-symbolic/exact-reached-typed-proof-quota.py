"""Reached character and product theorems and capped ordinary paths share their live call histories."""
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



def build_source(shape, refute, prior):
    relation = "!=" if refute else "=="
    prefix = 'core.require(false, {.stdout="";.stderr="PREFIX";.code=0;.files=[];});' if prior else ""
    if shape == "char":
        return f"""%%start
char(char) identity=fn(value) {{value}};
proof preserved for identity(entry)->(out) where(entry=='β') ensures(out{relation}'β') {{}}
{prefix}
char start='β';
char first=identity(start);
char ignored=identity('a');
char second=identity(first);
%%end"""
    if shape == "product":
        return f"""%%start
(char,u8)(u8) paired=fn(number) {{'β',number}};
proof preserved for paired(entry)->(letter,code) where(entry==3) ensures(letter{relation}'β') {{}}
{prefix}
char first, u8 code=paired(3);
char ignored, u8 other=paired(5);
char second, u8 again=paired(code);
%%end"""
    raise ValueError(shape)


with tempfile.TemporaryDirectory(prefix="dev3-reached-typed-theorem") as stage:
    count = 0
    for target,shape,refute,prior in product(("native","wasm-wasip1"),
            ("char","product"),(False,True),(False,True)):
        root=Path(stage)/str(count)
        (root/"src").mkdir(parents=True)
        (root/"wosy.toml").write_text(manifest.format(output=target))
        (root/"src/main.w").write_text(build_source(shape,refute,prior))
        for scope,quota in product(((),("--main-flow-only",),("--declared-package",)),
                                    ((),("--max-errors","2"),("--all-errors",))):
            actual=subprocess.run([cli,"check",*scope,*quota],cwd=root,capture_output=True,timeout=20)
            assert actual.returncode==int(refute) and not actual.stdout,(target,shape,refute,prior,scope,quota,actual)
            assert actual.stderr.startswith(b"PREFIX")==prior,actual
            formal=2 if quota==("--all-errors",) else ((2 if quota else 1)-int(prior))
            assert actual.stderr.count(b"proof obligation failed")==int(refute)*formal,actual
            if formal and refute:
                assert b"applicable call" in actual.stderr and "β".encode() in actual.stderr,actual
            else:
                assert actual.stderr==(b"PREFIX" if prior else b""),actual
            assert not list((root/".wosy/outputs/check").glob("*")),actual
            count+=1
print(f"{count} reached typed theorem checks preserve authored prefixes and formal verdicts")
