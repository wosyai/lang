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
    for target, pair in product(("native","wasm-wasip1"),(None,(0,0),(0,1),(-3,4),(-10,11),(-11,10),(1,2))):
        (root/"wosy.toml").write_text(manifest.format(output=target),encoding="utf-8")
        launcher="" if pair is None else f"audit({pair[0]},{pair[1]});"
        (root/"src/main.w").write_text(f"""%%start
(i64,i64)(i64,i64) equal_values=fn(a,b) {{
    core.narrow(a == b,{report(191,"DIFFERENT")});
    a,b
}};
(i64,i64)(i64,i64) pack=fn(a,b) {{
    core.narrow(a < b,{report(188,"ORDER")});
    core.narrow(b >= -10,{report(190,"BOUNDED-RIGHT")});
    core.narrow(b <= 10,{report(190,"BOUNDED-RIGHT")});
    core.narrow(a >= -10,{report(189,"BOUNDED-LEFT")});
    core.narrow(a <= 10,{report(189,"BOUNDED-LEFT")});
    i64 first,i64 second=equal_values(1-a,b);
    core.require(first == second,{report(194,"DETACHED-REFLECTION")});
    a,second
}};
unit(i64,i64) audit=fn(left,right) {{
    i64 original,i64 actual=pack(left,right);
    core.require(original == left,{report(193,"DETACHED-LEFT")});
    core.require(actual == right,{report(194,"DETACHED-RIGHT")});
    core.require(original < actual,{report(195,"LOST-ORDER")});
    core.require(original < -9,{report(196,"PRESENT","original")});
}};
{launcher}
%%end""",encoding="utf-8")
        out=root/".wosy/outputs/check"
        for scope,quota in product(((),("--main-flow-only",),("--declared-package",)),
                                   ((),("--max-errors","2"),("--all-errors",))):
            proc=subprocess.run([cli,"check",*scope,*quota],cwd=root,capture_output=True,timeout=20)
            if pair is None and scope==("--main-flow-only",): expected=(0,b"",b"")
            elif pair is not None and pair[0]>=pair[1]: expected=(188,b"",b"ORDER")
            elif pair is not None and abs(pair[1])>10: expected=(190,b"",b"BOUNDED-RIGHT")
            elif pair is not None and abs(pair[0])>10: expected=(189,b"",b"BOUNDED-LEFT")
            elif pair is not None and sum(pair)!=1: expected=(191,b"",b"DIFFERENT")
            else: expected=(196,b"",b"PRESENT")
            assert (proc.returncode,proc.stdout,proc.stderr)==expected,(target,pair,scope,quota,proc)
            files={p.name:p.read_bytes() for p in out.glob("*.json")}
            if expected[0]==196:
                value=(b'{"type":{"kind":"i64"},"value":{"kind":"range","minimum":-9,"maximum":0}}\n'
                       if pair is None else ('{"type":{"kind":"i64"},"value":%d}\n' % pair[0]).encode())
                assert files=={"sample.json":value},(target,pair,scope,quota,files)
            else:
                assert not files,(target,pair,scope,quota,files)
            for p in out.glob("*.json"): p.unlink()
            count+=1
print(f"{count} reflected grouped actual arguments preserved caller correlation through a second typed call")
