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
    for target, pair, write in product(("native","wasm-wasip1"),(None,(3,2),(2,3),(3,3)),("caller","provider")):
        (root/"wosy.toml").write_text(manifest.format(output=target),encoding="utf-8")
        launcher="" if pair is None else f"audit({pair[0]},{pair[1]});"
        formal=(f'i64 saved=a; a=9; core.require(a == 9,{report(188,"WRITE")}); saved,b'
                if write=="provider" else "a,b")
        local=(f'i64 copy=a; a=10; core.require(a == 10,{report(189,"LOCAL")});'
                if write=="caller" else "i64 copy=a;")
        (root/"src/main.w").write_text(f"""%%start
(i64,i64)(i64,i64) pack=fn(a,b) {{
    core.narrow(a < b,{report(190,"PRUNED")});
    {formal}
}};
unit(i64,i64) audit=fn(left,right) {{
    i64 a,i64 b=pack(left,right);
    {local}
    core.require(copy == left,{report(193,"LEFT")});
    core.require(b == right,{report(194,"RIGHT")});
    core.require(copy < b,{report(195,"DETACHED")});
    core.require(copy >= b,{report(196,"PRESENT","copy")});
}};
{launcher}
%%end""",encoding="utf-8")
        out=root/".wosy/outputs/check"
        for scope,quota in product(((),("--main-flow-only",),("--declared-package",)),
                                   ((),("--max-errors","2"),("--all-errors",))):
            proc=subprocess.run([cli,"check",*scope,*quota],cwd=root,capture_output=True,timeout=20)
            if pair is None and scope==("--main-flow-only",): expected=(0,b"",b"")
            elif pair is not None and pair[0]>=pair[1]: expected=(190,b"",b"PRUNED")
            else: expected=(196,b"",b"PRESENT")
            assert (proc.returncode,proc.stdout,proc.stderr)==expected,(target,pair,scope,quota,proc)
            files={p.name:p.read_bytes() for p in out.glob("*.json")}
            if expected[0]==196:
                value=(b'{"type":{"kind":"i64"},"value":{"kind":"range","minimum":-9223372036854775808,"maximum":9223372036854775806}}\n'
                       if pair is None else b'{"type":{"kind":"i64"},"value":2}\n')
                assert files=={"sample.json":value},(target,pair,scope,quota,files)
            else:
                assert not files,(target,pair,scope,quota,files)
            for p in out.glob("*.json"): p.unlink()
            count+=1
print(f"{count} wide relations preserved the correct pre-write value after literal reassignment")
