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




with tempfile.TemporaryDirectory(prefix="dev3-grouped-pair-total-") as directory:
    root=Path(directory); (root/"src").mkdir()
    count=0
    for target, pair in product(("native","wasm-wasip1"),(None,(3,2),(2,3),(3,3))):
        (root/"wosy.toml").write_text(manifest.format(output=target),encoding="utf-8")
        launcher="" if pair is None else f"audit({pair[0]},{pair[1]});"
        (root/"src/main.w").write_text(f"""%%start
(i64,i64)(i64,i64) pack=fn(a,b) {{
    a,b
}};
i64(i64,i64) largest=fn(a,b) {{
    if (a < b) {{ b }} else {{ a }}
}};
unit(i64,i64) audit=fn(left,right) {{
    i64 a,i64 b=pack(left,right);
    core.require(a == left,{report(193,"LEFT")});
    core.require(b == right,{report(194,"RIGHT")});
    i64 chosen=largest(a,b);
    core.require(chosen >= a && chosen >= b,{report(195,"LOWEST")});
    core.require(chosen == a || chosen == b,{report(196,"DETACHED")});
}};
{launcher}
%%end""",encoding="utf-8")

        for scope,quota in product(((),("--main-flow-only",),("--declared-package",)),
                                   ((),("--max-errors","2"),("--all-errors",))):
            proc=subprocess.run([cli,"check",*scope,*quota],cwd=root,capture_output=True,timeout=20)
            assert (proc.returncode,proc.stdout,proc.stderr)==(0,b"",b""),(target,pair,scope,quota,proc)
            count+=1
print(f"{count} return paths proved both comparison sides and equality through a grouped producer")
