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
    for target, pair in product(("native","wasm-wasip1"),(None,(38,39),(39,40),(38,38),(2,3),(0,2))):
        (root/"wosy.toml").write_text(manifest.format(output=target),encoding="utf-8")
        launcher="" if pair is None else f"audit({pair[0]},{pair[1]});"
        (root/"src/main.w").write_text(f"""%%start
(i64,i64)(i64,i64) pack=fn(a,b) {{
    core.narrow(a < b,{report(190,"PRUNED")});
    a,b
}};
unit(i64,i64) audit=fn(left,right) {{
    i64 a,i64 b=pack(left,right);
    core.require(a == left,{report(193,"LEFT")});
    core.require(b == right,{report(194,"RIGHT")});
    core.narrow(a >= -50,{report(180,"LOW-A")});
    core.narrow(a <= 50,{report(181,"HIGH-A")});
    core.narrow(a != 0,{report(182,"ZERO-A")});
    core.narrow(b >= -40,{report(183,"LOW-B")});
    core.narrow(b <= 40,{report(184,"HIGH-B")});
    core.narrow(b != 0,{report(185,"ZERO-B")});
    core.require(a < b,{report(195,"DETACHED")});
    core.require(a < 38,{report(196,"PRESENT","b")});
}};
{launcher}
%%end""",encoding="utf-8")
        out=root/".wosy/outputs/check"
        for scope,quota in product(((),("--main-flow-only",),("--declared-package",)),
                                   ((),("--max-errors","2"),("--all-errors",))):
            proc=subprocess.run([cli,"check",*scope,*quota],cwd=root,capture_output=True,timeout=20)
            if pair is None and scope==("--main-flow-only",): expected=(0,b"",b"")
            elif pair is not None and pair[0]>=pair[1]: expected=(190,b"",b"PRUNED")
            elif pair is not None and pair[0]==0: expected=(182,b"",b"ZERO-A")
            elif pair is not None and pair[0]<38: expected=(0,b"",b"")
            else: expected=(196,b"",b"PRESENT")
            assert (proc.returncode,proc.stdout,proc.stderr)==expected,(target,pair,scope,quota,proc)
            files={p.name:p.read_bytes() for p in out.glob("*.json")}
            if expected[0]==196:
                value=(b'{"type":{"kind":"i64"},"value":{"kind":"range","minimum":39,"maximum":40}}\n'
                       if pair is None else ('{"type":{"kind":"i64"},"value":%d}\n'%pair[1]).encode())
                assert files=={"sample.json":value},(target,pair,scope,quota,files)
            else:
                assert not files,(target,pair,scope,quota,files)
            for p in out.glob("*.json"): p.unlink()
            count+=1
print(f"{count} exact rows kept correlations across disjoint lexical intervals")
