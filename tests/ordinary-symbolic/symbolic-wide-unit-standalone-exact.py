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




programs=(
    ("core.require(a < b,REPORT);",196),
    ("core.require(a < b,REPORT); core.narrow(a <= 10,REPORT);",196),
    ("core.narrow(a < b,REPORT); core.require(a < b,REPORT);",0),
)
total=0
with tempfile.TemporaryDirectory(prefix="dev3-symbolic-unit-standalone-") as path:
    root=Path(path); (root/"src").mkdir()
    for target,(body,code) in product(("native","wasm-wasip1"),programs):
        (root/"wosy.toml").write_text(manifest.format(output=target),encoding="utf-8")
        body=body.replace("REPORT",report(196,"ORDER"))
        (root/"src/main.w").write_text(f"%%start\nunit(i64,i64) audit=fn(a,b){{{body}}};\n%%end\n",encoding="utf-8")
        for scope,quota in product(((),("--main-flow-only",),("--declared-package",)),
                                   ((),("--max-errors","2"),("--all-errors",))):
            result=subprocess.run([cli,"check",*scope,*quota],cwd=root,capture_output=True,timeout=20)
            selected=0 if scope==("--main-flow-only",) else code
            assert (result.returncode,result.stdout,result.stderr)==(selected,b"",b"ORDER" if selected else b""),(
                target,body,scope,quota,result)
            total+=1
print(f"{total} standalone wide Unit cases preserved authored Narrow and Require across quotas")
