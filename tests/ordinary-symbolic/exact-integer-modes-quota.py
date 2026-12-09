"""Exact arithmetic modes use the original signed/unsigned type width."""
from itertools import product
import json
from pathlib import Path
import subprocess
import sys
import tempfile
cli=Path(sys.argv[1]).resolve(strict=True)
manifest = """[package]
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

targets=("native","wasm-wasip1")
modes=("@","|")
quotas=((),("--max-errors","2"),("--all-errors",))
widths=(("i8",8,True),("u8",8,False),("i16",16,True),("u16",16,False),
        ("i32",32,True),("u32",32,False),("i64",64,True),("u64",64,False),
        ("i128",128,True),("u128",128,False))
def cases(minimum,maximum,signed):
    yield "+",maximum,1
    yield "+",minimum,-1 if signed else 1
    yield "-",minimum,1
    yield "-",maximum,-1 if signed else 1
    yield "*",maximum,2
    yield "*",minimum,-1 if signed else 2
    yield "/",minimum,-1 if signed else 1
    yield "%",minimum,-1 if signed else 1
    yield "/",(-7 if signed else 7),3
    yield "%",(-7 if signed else 7),3

def mathematical(operator,left,right):
    if operator=="+": return left+right
    if operator=="-": return left-right
    if operator=="*": return left*right
    quotient=(abs(left)//abs(right))*(-1 if (left<0)!=(right<0) else 1)
    return quotient if operator=="/" else left-quotient*right

count=0
for target, (kind,bits,signed), mode,bad,quota in product(targets,widths,modes,(False,True),quotas):
    minimum=-(1<<(bits-1)) if signed else 0
    maximum=(1<<(bits-int(signed)))-1
    for operator,left,right in cases(minimum,maximum,signed):
        value=mathematical(operator,left,right)
        expected=min(maximum,max(minimum,value)) if mode=="|" else minimum+(value-minimum)%(1<<bits)
        with tempfile.TemporaryDirectory(prefix="dev3-exact-integer-mode-") as temp:
            root=Path(temp)
            (root/"src").mkdir()
            (root/"wosy.toml").write_text(manifest.format(output=target))
            relation="!=" if bad else "=="
            (root/"src/main.w").write_text(f"""%%start
{kind} lhs={left};
{kind} rhs={right};
{kind} result=lhs {operator}{mode} rhs;
core.require(result {relation} {expected},{{.stdout="";.stderr="MODE";.code=118;
    .files=[{{.path="mode.json";.state=result;}}];}});
%%end""")
            observed=subprocess.run([cli,"check",*quota],cwd=root,capture_output=True,timeout=15)
            assert (observed.returncode,observed.stdout,observed.stderr)==((118,b"",b"MODE") if bad else (0,b"",b"")),(target,kind,operator,mode,left,right,bad,quota,observed)
            witness=root/".wosy/outputs/check/mode.json"
            assert witness.is_file()==bad
            if bad:
                decoded=json.loads(witness.read_text())
                assert decoded["type"]=={"kind":kind} and int(decoded["value"])==expected,decoded
            assert not list(root.rglob("artifact-manifest.json"))
            count+=1
print(f"{count} exact fixed-width integer mode queries preserve original typed values")
