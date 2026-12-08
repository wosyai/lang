"""Composed character, product and fixed-array theorems and capped ordinary paths share their live call histories."""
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




def source(refute, prior, array_first):
    prefix = 'core.require(false, {.stdout="";.stderr="PREFIX";.code=0;.files=[];});' if prior else ""
    array_call = "u8[1] cells=build();"
    array_before, array_after = (array_call, "") if array_first else ("", array_call)
    character = "!=" if refute=="char" else "=="
    result = "!=" if refute=="pair" else "=="
    cell = "!=" if refute=="array" else "=="
    return f"""%%start
char(char) identity=fn(value) {{value}};
(char,u8)(u8) pair=fn(number) {{'β',number}};
u8[1]() build=fn {{[7]}};
proof preserved for identity(entry)->(out) where(entry=='β') ensures(out{character}'β') {{}}
proof product for pair(entry)->(letter,code) where(entry==3) ensures(code{result}3) {{}}
proof sole for build()->(items) forall(u64 i where i==0) ensures(items[i]{cell}7) {{}}
{prefix}
{array_before}
char first=identity('β');
char second, u8 code=pair(3);
{array_after}
%%end"""


with tempfile.TemporaryDirectory(prefix="dev3-mixed-typed-theorem") as stage:
    count = 0
    for target,refute,prior,array_first in product(("native","wasm-wasip1"),
            (None,"char","pair","array"),(False,True),(False,True)):
        root=Path(stage)/str(count)
        (root/"src").mkdir(parents=True)
        (root/"wosy.toml").write_text(manifest.format(output=target))
        (root/"src/main.w").write_text(source(refute,prior,array_first))
        for scope,quota in product(((),("--main-flow-only",),("--declared-package",)),
                                    ((),("--max-errors","2"),("--all-errors",))):
            actual=subprocess.run([cli,"check",*scope,*quota],cwd=root,capture_output=True,timeout=20)
            assert actual.returncode==int(bool(refute)) and not actual.stdout,(target,refute,prior,array_first,scope,quota,actual)
            assert actual.stderr.startswith(b"PREFIX")==prior,actual
            if refute and (not prior or quota):
                assert actual.stderr.count(b"proof obligation failed")==1,actual
            else:
                assert actual.stderr==(b"PREFIX" if prior else b""),actual
            assert not list((root/".wosy/outputs/check").glob("*")),actual
            count+=1
print(f"{count} mixed typed theorem checks preserve shared path budgets")
