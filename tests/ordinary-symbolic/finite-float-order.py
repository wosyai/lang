"""Expose joint output aliases of a direct typed call in a symbolic lexical scope."""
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





with tempfile.TemporaryDirectory(prefix="dev3-finite-float-order-") as directory:
    root=Path(directory); (root/"src").mkdir()
    count=0
    for target,ty,shape in product(("native","wasm-wasip1"),("f32","f64"),
                                   ("transitive","reflected","whole-narrow","constant-threshold")):
        (root/"wosy.toml").write_text(manifest.format(output=target),encoding="utf-8")
        first=report(196,"FIRST")
        second=report(197,"SECOND")
        denied=report(199,"IMPOSSIBLE")
        prune=report(195,"PRUNED")
        if shape=="transitive":
            steps=f"""core.narrow(a < b,{prune}); core.narrow(b < c,{prune});
                core.require(a < c,{denied}); core.require(a >= c,{first}); core.require(a >= c,{second});"""
        elif shape=="reflected":
            steps=f"""core.narrow(a < -b,{prune}); core.narrow(b == c,{prune});
                core.require(a < -c,{denied}); core.require(a >= -c,{first}); core.require(a >= -c,{second});"""
        elif shape=="whole-narrow":
            steps=f"""core.narrow(a < b,{prune}); core.narrow(b < c,{prune});
                core.narrow(a >= c,{prune}); core.require(false,{denied});"""
        else:
            steps=f"""core.narrow(a > 0.0,{prune}); core.narrow(a == b,{prune}); core.narrow(b == c,{prune});
                core.require(c > -0.0,{denied}); core.require(c <= 0.0,{first}); core.require(c <= 0.0,{second});"""
        (root/"src/main.w").write_text(f"""%%start
unit({ty},{ty},{ty}) inspect=fn(a,b,c) {{ {steps} }};
%%end""",encoding="utf-8")
        for scope,quota in product(((),("--main-flow-only",),("--declared-package",)),
                                   ((),("--max-errors","2"),("--all-errors",))):
            proc=subprocess.run([cli,"check",*scope,*quota],cwd=root,capture_output=True,timeout=20)
            if scope==("--main-flow-only",): expected=(0,b"",b"")
            elif shape=="whole-narrow": expected=(195,b"",b"PRUNED")
            else: expected=(196,b"",b"FIRST"+(b"SECOND" if quota else b""))
            assert (proc.returncode,proc.stdout,proc.stderr)==expected,(target,ty,shape,scope,quota,proc)
            count+=1
print(f"{count} finite f32/f64 relation checks preserved signs, zero, reachability, and authored quotas")
