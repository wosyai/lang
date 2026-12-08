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
    core.narrow(a > 0,{report(190,"PRUNED")});
    core.narrow(a < 6,{report(190,"PRUNED")});
    core.narrow(b > 0,{report(190,"PRUNED")});
    core.narrow(b < 6,{report(190,"PRUNED")});
    core.narrow(a < b,{report(190,"PRUNED")});
    a,b
}};
unit(i8,i8) audit=fn(left,right) {{
    i8 a,i8 b=pack(left,right);
    core.require(a == left,{report(193,"LEFT")});
    core.require(b == right,{report(194,"RIGHT")});
    core.require(a < b,{report(195,"DETACHED")});
    core.require(a >= b,{report(196,"PRESENT")});
}};
{launcher}
%%end""",encoding="utf-8")
        for scope,quota in product(((),("--main-flow-only",),("--declared-package",)),
                                   ((),("--max-errors","2"),("--all-errors",))):
            proc=subprocess.run([cli,"check",*scope,*quota],cwd=root,capture_output=True,timeout=20)
            if pair is None and scope==("--main-flow-only",): expected=(0,b"",b"")
            elif pair is not None and pair[0]>=pair[1]: expected=(190,b"",b"PRUNED")
            else: expected=(196,b"",b"PRESENT")
            assert (proc.returncode,proc.stdout,proc.stderr)==expected,(target,pair,scope,quota,proc)
            count+=1
print(f"{count} grouped return traces retained their binary relation and original parameters")

# Two aliases of one original scalar cannot satisfy a strict order.
with tempfile.TemporaryDirectory(prefix="dev3-grouped-pair-relation-") as directory:
    root=Path(directory); (root/"src").mkdir()
    count=0
    for target, point in product(("native","wasm-wasip1"),(None,1,2,4)):
        (root/"wosy.toml").write_text(manifest.format(output=target),encoding="utf-8")
        launcher="" if point is None else f"audit({point});"
        (root/"src/main.w").write_text(f"""%%start
(i8,i8)(i8,i8) pack=fn(a,b) {{
    core.narrow(a > 0,{report(190,"PRUNED")});
    core.narrow(a < 6,{report(190,"PRUNED")});
    core.narrow(b > 0,{report(190,"PRUNED")});
    core.narrow(b < 6,{report(190,"PRUNED")});
    core.narrow(a < b,{report(190,"PRUNED")});
    a,b
}};
unit(i8) audit=fn(input) {{
    i8 left=input;
    i8 right=input;
    i8 a,i8 b=pack(left,right);
    core.require(a == left,{report(193,"LEFT")});
    core.require(b == right,{report(194,"RIGHT")});
    core.require(a < b,{report(195,"DETACHED")});
    core.require(a >= b,{report(196,"PRESENT")});
}};
{launcher}
%%end""",encoding="utf-8")
        for scope,quota in product(((),("--main-flow-only",),("--declared-package",)),
                                   ((),("--max-errors","2"),("--all-errors",))):
            proc=subprocess.run([cli,"check",*scope,*quota],cwd=root,capture_output=True,timeout=20)
            if point is None and scope==("--main-flow-only",): expected=(0,b"",b"")
            else: expected=(190,b"",b"PRUNED")
            assert (proc.returncode,proc.stdout,proc.stderr)==expected,(target,point,scope,quota,proc)
            count+=1
print(f"{count} grouped return traces with two aliases reject an impossible strict order")
