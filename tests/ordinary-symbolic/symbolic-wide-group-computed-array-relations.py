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
    for target, pair, extra in product(("native","wasm-wasip1"),(None,(3,2),(2,3),(3,3)),(0,1)):
        (root/"wosy.toml").write_text(manifest.format(output=target),encoding="utf-8")
        launcher="" if pair is None else f"audit({pair[0]},{pair[1]});"
        extent="b+1" if extra else "b"
        second_check="second_len > right" if extra else "second_len == right"
        (root/"src/main.w").write_text(f"""%%start
(u64,u64)(u64,u64) pack=fn(a,b) {{
    core.narrow(a < b,{report(190,"PRUNED")});
    a,b
}};
unit(u64,u64) audit=fn(left,right) {{
    core.narrow(left >= 1,{report(180,"ONE")});
    core.narrow(right <= 1024,{report(181,"LIMIT")});
    u64 a,u64 b=pack(left,right);
    i8[a] first;
    i8[{extent}] second;
    u64 first_len=core.array_len(&first);
    u64 second_len=core.array_len(&second);
    core.require(first_len == left,{report(193,"LEFT")});
    core.require({second_check},{report(194,"RIGHT")});
    core.require(first_len < second_len,{report(195,"DETACHED")});
    core.require(first_len >= second_len,{report(196,"PRESENT","second_len")});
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
                value=(('{"type":{"kind":"u64"},"value":{"kind":"range","minimum":%d,"maximum":%d}}\n'
                        %(2+extra,1024+extra)).encode()
                       if pair is None else ('{"type":{"kind":"u64"},"value":%d}\n'%(3+extra)).encode())
                assert files=={"sample.json":value},(target,pair,scope,quota,files)
            else:
                assert not files,(target,pair,scope,quota,files)
            for p in out.glob("*.json"): p.unlink()
            count+=1
print(f"{count} array lengths retained their exact allocated coordinate and pair order")
