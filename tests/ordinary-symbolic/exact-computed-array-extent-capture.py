"""An allocation retains the original typed formula after a local is rewritten."""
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


def report(code, label):
    return f'{{ .stdout = ""; .stderr = "{label}"; .code = {code}; .files = []; }}'





outside=report(239,"OUTSIDE")
lost=report(240,"DETACHED")
with tempfile.TemporaryDirectory(prefix="dev3-captured-computed-extent") as directory:
    root=Path(directory); (root/"src").mkdir(); checks=0
    for target,reached,kind in product(("native","wasm-wasip1"),(False,True),("named","inline","plain-alias")):
        (root/"wosy.toml").write_text(manifest.format(output=target))
        watches="".join(f"core.narrow({v}<=16,{outside});" for v in "abc")
        source="a+(b+c)" if kind=="inline" else "chosen"
        setup=f"u64 partial=b+c;u64 chosen=a+partial;"
        if kind=="plain-alias": setup=f"u64 partial=b+c;u64 original=a+partial;u64 chosen=original;"
        code=f"{watches}{setup}u64 expected=chosen;core.narrow(expected>=1,{outside});core.narrow(expected<=16,{outside});"
        code+=f"i8[{source}] capsule;chosen=30;u64 extent=core.array_len(&capsule);"
        code+=f"core.require(extent==expected,{lost});core.require(extent<chosen,{lost});core.require(chosen==30,{lost});"
        main=f"unit(u64,u64,u64) verify=fn(a,b,c) {{{code}}};"
        if reached: main+="verify(1,2,3);"
        (root/"src/main.w").write_text("%%start\n"+main+"\n%%end")
        for scope,quota in product(((),("--main-flow-only",),("--declared-package",)),((),("--max-errors","2"),("--all-errors",))):
            p=subprocess.run([cli,"check",*scope,*quota],cwd=root,capture_output=True,timeout=20)
            assert (p.returncode,p.stdout,p.stderr)==(0,b"",b""),(target,reached,kind,scope,quota,p)
            checks+=1
print(f"{checks} symbolic and reached computed extents preserve the pre-write value")
