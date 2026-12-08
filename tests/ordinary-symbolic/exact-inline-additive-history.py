"""Inline typed arithmetic retains its original inputs and associations."""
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





cap=1<<39
pruned=report(221,"PRUNED")
invalid=report(222,"INVALID")
real=report(223,"REAL")
with tempfile.TemporaryDirectory(prefix="dev3-additive-tree") as directory:
    root=Path(directory)
    (root/"src").mkdir()
    (root/"stats"/"src").mkdir(parents=True)
    total=0
    for target,ty,shape in product(("native","wasm-wasip1"),("i64","u64","i128","u128"),
                                  ("startup","dependency","symbolic","scale","subtract","fail")):
        (root/"wosy.toml").write_text(manifest.format(output=target)+(
            '\n[dependencies.stats]\npath="stats"\n' if shape=="dependency" else ""))
        narrowed="".join(f"core.narrow({x}>=0,{pruned});core.narrow({x}<={cap},{pruned});" for x in "abc")
        clipped=f"core.narrow(sum<={cap},{pruned});"
        source=f"{ty} sum=a+(b+c);"
        test=f"core.require(sum>=a,{invalid});"
        if shape=="scale":
            source=f"{ty} sum=2*(a+(b+c));"
            test+=f"core.require(b<{cap},{invalid});"
        if shape=="subtract":
            if ty.startswith("u"): continue
            source=f"{ty} sum=a-(b+c);"
            clipped=f"core.narrow(sum>=0,{pruned});"
            test=f"core.require(sum<=a,{invalid});"
        if shape=="fail":
            test=f"core.require(sum==0,{real});"
        declaration=f"unit({ty},{ty},{ty}) verify=fn(a,b,c) {{{narrowed}{source}{clipped}{test}}};"
        if shape=="dependency":
            (root/"stats"/"wosy.toml").write_text(manifest.format(output=target).replace('name = "app"','name = "stats"'))
            (root/"stats"/"src"/"main.w").write_text("%%start\n"+declaration+"\n%%end")
            main='dep=namespace stats "main.w"; dep.verify(3,2,1);'
        else:
            main=declaration+(" verify(3,2,1);" if shape=="startup" else "")
        (root/"src"/"main.w").write_text("%%start\n"+main+"\n%%end")
        for scope,quota in product(((),("--main-flow-only",),("--declared-package",)),((),("--all-errors",))):
            result=subprocess.run([cli,"check",*scope,*quota],cwd=root,capture_output=True,timeout=12)
            expected=(223,b"",b"REAL") if shape=="fail" and scope!=("--main-flow-only",) else (0,b"",b"")
            assert (result.returncode,result.stdout,result.stderr)==expected,(target,ty,shape,scope,quota,result)
            total+=1
print(f"{total} inline trees retain typed calculations, honest requirements, and reached dependency values")
