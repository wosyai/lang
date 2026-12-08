"""Prove a reflected scalar against its original checked entry axis."""
from itertools import product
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


import json

def report(code, label, state=False):
    files = '[{.path="entry.json";.state=entry;},{.path="reflect.json";.state=reflected;}]' if state else "[]"
    return f'{{.stdout="";.stderr="{label}";.code={code};.files={files};}}'

count = 0
for target, width, signed, refute, quota in product(
    ("native", "wasm-wasip1"), (8, 16, 32), (False, True), (False, True),
    ((), ("--max-errors", "2"), ("--all-errors",)),
):
    ty = ("i" if signed else "u") + str(width)
    if signed:
        body=f"""
            core.narrow(entry>=-4,{report(49,'LOW')});
            core.narrow(entry<=1,{report(50,'HIGH')});
            {ty} reflected=-3-entry;
            if (reflected>entry) {{
                core.require(entry<={-3 if refute else -2},{report(51,'REFLECT',True)});
            }} else {{ core.require(entry>=-1,{report(52,'WRONG-BRANCH')}); }};
            core.require(reflected!=entry,{report(53,'NOT-EQUAL')});
        """
        values = (-2,-1)
    else:
        body=f"""
            core.narrow(entry<=4,{report(49,'HIGH')});
            {ty} reflected=4-entry;
            core.narrow(reflected==entry,{report(50,'DIAGONAL')});
            core.require(entry=={0 if refute else 2},{report(51,'REFLECT',True)});
        """
        values=(2,2)
    with tempfile.TemporaryDirectory(prefix="dev3-reflected-check-") as stage:
        root=Path(stage)
        (root/"src").mkdir()
        (root/"wosy.toml").write_text(manifest.format(output=target))
        (root/"src/main.w").write_text(f"%%start unit({ty}) inspect=fn(entry) {{{body}}}; %%end")
        result=subprocess.run([cli,"check",*quota],cwd=root,capture_output=True,timeout=20)
        assert (result.returncode,result.stdout,result.stderr)==(
            (51,b"",b"REFLECT") if refute else (0,b"",b"")), (target,ty,refute,quota,result)
        folder=root/".wosy/outputs/check"
        assert sorted(file.name for file in folder.glob("*"))==(["entry.json","reflect.json"] if refute else [])
        if refute:
            for name,value in zip(("entry.json","reflect.json"),values):
                assert json.loads((folder/name).read_text())=={"type":{"kind":ty},"value":value}
        count+=1
print(f"{count} reflected scalar analyses preserve the exact signed and unsigned witnesses")
