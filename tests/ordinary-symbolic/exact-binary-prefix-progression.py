"""A named proof can follow an exact ordinary prefix larger than an executable enumeration."""
from itertools import product
import json
from pathlib import Path
import subprocess
import sys
import tempfile
cli = Path(sys.argv[1]).resolve(strict=True)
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

cases=(
    ("small", "u64", 6, 2, 1),
    ("ordinary-long", "u64", 10**15, 2, 1),
    ("different-axis-outside", "u64", 10**15, 9, 1),
    ("odd-stride", "u64", 10**15+1, 2, 2),
    ("even-stride", "u64", 10**15, 2, 2),
    ("negative-rising", "i64", -10**15, 2, 1),
    ("outside-only", "u64", 5, 2, 1),
)
count=0
for target,(case,ty,major,minor,stride),depth,(bad,theorem),scope,quota in product(
    ("native","wasm-wasip1"),cases,(0,1),((False,7),(True,7),(False,8)),
    ((),("--main-flow-only",),("--declared-package",)),
    ((),("--max-errors","2"),("--all-errors",)),
):
    goal=f"out == {theorem}"
    bound=stride-1
    runtime=f'if(major>{bound}){{descend(major-{stride},minor)}}else{{if(minor>0){{descend(major,minor-1)}}else{{7}}}}'
    steps=f'if(p>{bound}){{core.use(rank(p-{stride},s));}}else{{if(s>0){{core.use(rank(p,s-1));}}else{{core.show({goal});}}}}'
    if ty=="i64":
        runtime='if(major<0){descend(major+1,minor)}else{'+runtime+'}'
        steps='if(p<0){core.use(rank(p+1,s));}else{'+steps+'}'
    expected=7
    if case=="outside-only":
        expected=9
        runtime='if(major>4){if(major<1000000000000000){descend(major+1,minor)}else{9}}else{'+runtime+'}'
        steps='if(p>4){if(p<1000000000000000){core.use(rank(p+1,s));}else{core.show('+goal+');}}else{'+steps+'}'
    restriction="p >= 0 && " if ty=="i64" else ""
    relation="!=" if bad else "=="
    directive=f'core.require(result {relation} {expected},{{.stdout="";.stderr="VALUE";.code=113;.files=[{{.path="value.json";.state=result;}}];}});'
    consumer=f'u8 result=descend({major},{minor});\n{directive}'
    if depth:
        consumer=f'unit({ty},u8) inspect=fn(a,b){{u8 result=descend(a,b);{directive}}};\ninspect({major},{minor});'
    text=f"""%%start
u8({ty},u8) descend=fn(major,minor){{{runtime}}};
proof rank for descend(p,s) -> (out)
    where ({restriction}p <= 4 && s <= 3) ensures({goal}) decreases(p,s) {{ {steps} }}
{consumer}
%%end"""
    with tempfile.TemporaryDirectory(prefix="dev3-ranked-prefix-progression-") as tmp:
        root=Path(tmp)
        (root/"src").mkdir()
        (root/"src/main.w").write_text(text)
        (root/"wosy.toml").write_text(manifest.format(output=target))
        result=subprocess.run([cli,"check",*scope,*quota],cwd=root,capture_output=True,timeout=8)
        if theorem==8 and expected==7:
            assert (result.returncode,result.stdout)==(1,b""),(case,target,depth,quota,result)
            assert b"proof obligation failed" in result.stderr and b"out == 8" in result.stderr, result
            first={
                "small":(4,2), "ordinary-long":(4,2), "different-axis-outside":(0,3),
                "odd-stride":(3,2), "even-stride":(4,2), "negative-rising":(0,2),
            }[case]
            entry=f"call entry: argument 1 = {first[0]}, argument 2 = {first[1]}".encode()
            assert entry in result.stderr,(case,entry,result.stderr)
        else:
            assert (result.returncode,result.stdout,result.stderr)==((113,b"",b"VALUE") if bad else (0,b"",b"")),(case,target,depth,quota,bad,result)
        witness=root/".wosy/outputs/check/value.json"
        assert witness.is_file()==bad
        if bad: assert json.loads(witness.read_text())=={"type":{"kind":"u8"},"value":expected}
        assert not list(root.rglob("artifact-manifest.json"))
        count+=1
print(f"{count} exact finite prefix progressions preserve first proof entry and ordinary returns")
