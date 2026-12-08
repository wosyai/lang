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




# Grouped calls must retain the relation, not just the two projected ranges.
with tempfile.TemporaryDirectory(prefix="dev3-grouped-pair-relation-") as directory:
    root=Path(directory); (root/"src").mkdir()
    count=0
    for target, pair in product(("native","wasm-wasip1"),(None,(3,2),(2,3),(3,3))):
        (root/"wosy.toml").write_text(manifest.format(output=target),encoding="utf-8")
        launcher="" if pair is None else f"audit({pair[0]},{pair[1]});"
        (root/"src/main.w").write_text(f"""%%start
(i8,i8)(i8,i8) pack=fn(a,b) {{
    core.require(true,{report(190,"UNREACHABLE")});
    if (a < b) {{
        a,b
    }} else {{
        b,a
    }}
}};
unit(i8,i8) audit=fn(left,right) {{
    i8 smaller,i8 bigger=pack(left,right);
    core.require(smaller <= bigger,{report(195,"DETACHED")});
    core.require(smaller > bigger,{report(196,"SORTED")});
}};
{launcher}
%%end""",encoding="utf-8")
        for scope,quota in product(((),("--main-flow-only",),("--declared-package",)),
                                   ((),("--max-errors","2"),("--all-errors",))):
            proc=subprocess.run([cli,"check",*scope,*quota],cwd=root,capture_output=True,timeout=20)
            if pair is None and scope==("--main-flow-only",): expected=(0,b"",b"")
            elif pair is None and quota: expected=(196,b"",b"SORTEDSORTED")
            else: expected=(196,b"",b"SORTED")
            assert (proc.returncode,proc.stdout,proc.stderr)==expected,(target,pair,scope,quota,proc)
            count+=1
print(f"{count} grouped return traces preserved the ordering produced by a real conditional")
