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
    for target, pair, mode in product(("native","wasm-wasip1"),(None,(1,2,3),(3,2,1),(1,3,2),(1,1,3),(1,2,2)),("literal","initialized","computed")):
        (root/"wosy.toml").write_text(manifest.format(output=target),encoding="utf-8")
        if pair is None: launcher=""
        elif mode=="literal": launcher="audit(" + ",".join(map(str,pair)) + ");"
        elif mode=="initialized":
            launcher=f"i64 observed_third={pair[2]};\naudit({pair[0]},{pair[1]},observed_third);"
        else:
            launcher=f"i64 observed_third={pair[2]-1};\naudit({pair[0]},{pair[1]},observed_third+1);"
        (root/"src/main.w").write_text(f"""%%start
(i64,i64,i64)(i64,i64,i64) pack=fn(a,b,c) {{
    core.narrow(a < b,{report(190,"PRUNED-LEFT")});
    core.narrow(b < c,{report(191,"PRUNED-RIGHT")});
    a,b,c
}};
unit(i64,i64,i64) audit=fn(left,middle,right) {{
    i64 a,i64 b,i64 c=pack(left,middle,right);
    core.require(a == left,{report(193,"LEFT")});
    core.require(b == middle,{report(194,"MIDDLE")});
    core.require(c == right,{report(194,"RIGHT")});
    core.require(a < c,{report(195,"DETACHED")});
    core.require(a >= c,{report(196,"PRESENT","a")});
}};
{launcher}
%%end""",encoding="utf-8")
        out=root/".wosy/outputs/check"
        for scope,quota in product(((),("--main-flow-only",),("--declared-package",)),
                                   ((),("--max-errors","2"),("--all-errors",))):
            proc=subprocess.run([cli,"check",*scope,*quota],cwd=root,capture_output=True,timeout=20)
            if pair is None and scope==("--main-flow-only",): expected=(0,b"",b"")
            elif pair is not None and pair[0]>=pair[1]: expected=(190,b"",b"PRUNED-LEFT")
            elif pair is not None and pair[1]>=pair[2]: expected=(191,b"",b"PRUNED-RIGHT")
            else: expected=(196,b"",b"PRESENT")
            assert (proc.returncode,proc.stdout,proc.stderr)==expected,(target,pair,mode,scope,quota,proc)
            files={p.name:p.read_bytes() for p in out.glob("*.json")}
            if expected[0]==196:
                value=(b'{"type":{"kind":"i64"},"value":{"kind":"range","minimum":-9223372036854775808,"maximum":9223372036854775805}}\n'
                       if pair is None else b'{"type":{"kind":"i64"},"value":1}\n')
                assert files=={"sample.json":value},(target,pair,scope,quota,files)
            else:
                assert not files,(target,pair,scope,quota,files)
            for p in out.glob("*.json"): p.unlink()
            count+=1
print(f"{count} three-argument grouped returns preserved transitive ordering and exact authored range")
