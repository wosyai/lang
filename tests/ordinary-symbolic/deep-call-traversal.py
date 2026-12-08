"""Verify exact checked call traversal without a fixed shallow frame ceiling."""
from itertools import product
from pathlib import Path
import subprocess
import sys
import tempfile

cli = Path(sys.argv[1]).resolve(strict=True)
manifest = '''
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
'''

def report(code, label, expression=None):
    files = "[]" if expression is None else f'[{{ .path = "sample.json"; .state = {expression}; }}]'
    return f'{{ .stdout = ""; .stderr = "{label}"; .code = {code}; .files = {files}; }}'





with tempfile.TemporaryDirectory(prefix="dev3-ordinary-deep-shaped-") as directory:
    root=Path(directory); (root/"src").mkdir()
    count=0
    for target, depth, shape in product(("native","wasm-wasip1"),(65,128,256,512),("integer","unit","tuple")):
        (root/"wosy.toml").write_text(manifest.format(output=target),encoding="utf-8")
        names=["stage"+chr(97+i//26)+chr(97+i%26) for i in range(depth)]
        if shape=="integer":
            declarations=["i64(i64) stageaa=fn(n) { n+1 };"]
            declarations.extend(f"i64(i64) {stage}=fn(n) {{ i64 shifted=n+1; i64 returned={prior}(shifted); returned }};"
                for stage,prior in zip(names[1:],names))
            tail=f"i64 result={names[-1]}(0); core.require(result == {depth},{report(196,'WRONG')});"
        elif shape=="unit":
            declarations=[f"unit(i64) stageaa=fn(n) {{ core.require(n == {depth-1},{report(196,'WRONG')}); }};"]
            declarations.extend(f"unit(i64) {stage}=fn(n) {{ i64 shifted=n+1; {prior}(shifted); }};"
                for stage,prior in zip(names[1:],names))
            tail=f"{names[-1]}(0);"
        else:
            declarations=["(i64,i64)(i64,i64) stageaa=fn(a,b) { a,b };"]
            declarations.extend(f"(i64,i64)(i64,i64) {stage}=fn(a,b) {{ i64 head,i64 tail={prior}(a+1,b+2); head,tail }};"
                for stage,prior in zip(names[1:],names))
            tail=f"i64 received_left,i64 received_right={names[-1]}(0,0); core.require(received_left == {depth-1} && received_right == {2*(depth-1)},{report(196,'WRONG')});"
        (root/"src/main.w").write_text("%%start\n"+"\n".join(declarations)+"\n"+tail+"\n%%end",encoding="utf-8")
        for scope,quota in product(((),("--main-flow-only",),("--declared-package",)),
                                   ((),("--all-errors",))):
            proc=subprocess.run([cli,"check",*scope,*quota],cwd=root,capture_output=True,timeout=30)
            assert (proc.returncode,proc.stdout,proc.stderr)==(0,b"",b""),(
                target,depth,shape,scope,quota,proc.returncode,proc.stderr.splitlines()[:2])
            count+=1
print(f"{count} exact Integer, Unit and multi-result routes closed through 512 live authored frames")
