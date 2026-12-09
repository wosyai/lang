"""Authenticated calls carry exact sum facts in both directions."""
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
pass_count=0
with tempfile.TemporaryDirectory(prefix="dev3-cross-package-unit") as directory:
    root=Path(directory)
    (root/"src").mkdir()
    (root/"limits"/"src").mkdir(parents=True)
    for target,ty,arity,fails in product(("native","wasm-wasip1"),("i64","u64"),(2,3,4),(False,True)):
        (root/"wosy.toml").write_text(manifest.format(output=target)+'\n[dependencies.limits]\npath="limits"\n')
        (root/"limits"/"wosy.toml").write_text(manifest.format(output=target).replace('name = "app"','name = "limits"'))
        inputs="abcd"[:arity]
        narrowed="".join(f"core.narrow({name}>=0,{report(213,'PRUNED')});" for name in inputs)
        locals_ = f"{ty} sum2=a+b;"
        for index in range(2,arity):
            locals_ += f"{ty} sum{index+1}=sum{index}+{inputs[index]};"
        result_local = f"sum{arity}"
        checked=f"unit({','.join([ty]*arity)}) limit=fn({','.join(inputs)}) {{{narrowed}{locals_}core.require({result_local}<={cap},{report(214,'AUTHORED')});}};"
        (root/"limits"/"src"/"main.w").write_text("%%start\n"+checked+"\n%%end")
        args=[1]*(arity-1)+[cap if fails else 1]
        (root/"src"/"main.w").write_text(f'%%start\nlimits = namespace limits "main.w";\nlimits.limit({",".join(map(str,args))});\n%%end')
        for scope,quota in product(((),("--main-flow-only",),("--declared-package",)),((),("--max-errors","2"),("--all-errors",))):
            result=subprocess.run([cli,"check",*scope,*quota],cwd=root,capture_output=True,timeout=15)
            expected=(214,b"",b"AUTHORED") if fails else (0,b"",b"")
            assert (result.returncode,result.stdout,result.stderr)==expected,(target,ty,arity,fails,scope,quota,result)
            pass_count+=1
print(f"{pass_count} reached dependency Unit histories and authored outputs match")
