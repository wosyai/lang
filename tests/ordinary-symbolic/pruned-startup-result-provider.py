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





with tempfile.TemporaryDirectory(prefix="dev3-dormant-result-provider-") as directory:
    root=Path(directory); (root/"src").mkdir()
    count=0
    for target,nested in product(("native","wasm-wasip1"),(False,True)):
        (root/"wosy.toml").write_text(manifest.format(output=target),encoding="utf-8")
        helper="" if not nested else "(i64,i64)(i64,i64) relay=fn(a,b) { a,b };"
        received=("a,b" if not nested else "i64 x,i64 y=relay(a,b); x,y")
        (root/"src/main.w").write_text(f"""%%start
{helper}
(i64,i64)(i64,i64) provider=fn(a,b) {{
    core.require(a == b,{report(197,"DORMANT")});
    {received}
}};
(i64,i64)(i64,i64) pack=fn(a,b) {{
    core.narrow(a < b,{report(188,"ORDER")});
    i64 x,i64 y=provider(a,b);
    x,y
}};
unit(i64,i64) audit=fn(left,right) {{
    i64 x,i64 y=pack(left,right);
    core.require(x == left && y == right,{report(196,"LOST")});
}};
audit(0,0);
%%end""",encoding="utf-8")
        for scope,quota in product(((),("--main-flow-only",),("--declared-package",)),
                                   ((),("--max-errors","2"),("--all-errors",))):
            proc=subprocess.run([cli,"check",*scope,*quota],cwd=root,capture_output=True,timeout=20)
            expected=(188,b"",b"ORDER"+(b"DORMANT" if quota and scope!=("--main-flow-only",) else b""))
            assert (proc.returncode,proc.stdout,proc.stderr)==expected,(target,nested,scope,quota,proc)
            count+=1
print(f"{count} truly unused grouped providers are checked independently after startup pruning")
