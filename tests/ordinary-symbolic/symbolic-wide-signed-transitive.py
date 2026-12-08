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
    for target, pair in product(("native","wasm-wasip1"),(None,(0,1,2),(-8,9,10),(10,-9,-8),(0,0,2),(1,0,0))):
        (root/"wosy.toml").write_text(manifest.format(output=target),encoding="utf-8")
        launcher="" if pair is None else f"audit({pair[0]},{pair[1]},{pair[2]});"
        (root/"src/main.w").write_text(f"""%%start
i64(i64) plus_one=fn(value) {{
    core.narrow(value >= -10,{report(189,"BOUNDED-LEFT")});
    core.narrow(value <= 10,{report(189,"BOUNDED-LEFT")});
    1-value
}};
(i64,i64,i64)(i64,i64,i64) pack=fn(a,b,c) {{
    core.narrow(b >= -10,{report(190,"BOUNDED-RIGHT")});
    core.narrow(b <= 10,{report(190,"BOUNDED-RIGHT")});
    i64 returned=plus_one(a);
    core.narrow(returned == b,{report(191,"DIFFERENT")});
    core.narrow(c >= -10,{report(192,"BOUNDED-C")});
    core.narrow(c <= 10,{report(192,"BOUNDED-C")});
    core.narrow(b < c,{report(195,"BOUNDED-ORDER")});
    returned,b,c
}};
unit(i64,i64,i64) audit=fn(left,right,upper) {{
    i64 shifted,i64 b,i64 c=pack(left,right,upper);
    core.require(shifted == b,{report(193,"DETACHED-SIGNED")});
    core.require(b == right,{report(194,"DETACHED-RIGHT")});
    core.require(left != b,{report(197,"HALF-INTEGER")});

    core.require(shifted < c,{report(198,"LOST-JOINT-ORDER")});
    core.require(shifted >= c,{report(196,"PRESENT","left")});
}};
{launcher}
%%end""",encoding="utf-8")
        out=root/".wosy/outputs/check"
        for scope,quota in product(((),("--main-flow-only",),("--declared-package",)),
                                   ((),("--max-errors","2"),("--all-errors",))):
            proc=subprocess.run([cli,"check",*scope,*quota],cwd=root,capture_output=True,timeout=20)
            if pair is None and scope==("--main-flow-only",): expected=(0,b"",b"")
            elif pair is not None and abs(pair[1])>10: expected=(190,b"",b"BOUNDED-RIGHT")
            elif pair is not None and abs(pair[0])>10: expected=(189,b"",b"BOUNDED-LEFT")
            elif pair is not None and sum(pair[:2])!=1: expected=(191,b"",b"DIFFERENT")
            elif pair is not None and pair[1]>=pair[2]: expected=(195,b"",b"BOUNDED-ORDER")
            else: expected=(196,b"",b"PRESENT")
            assert (proc.returncode,proc.stdout,proc.stderr)==expected,(target,pair,scope,quota,proc)
            files={p.name:p.read_bytes() for p in out.glob("*.json")}
            if expected[0]==196:
                value=(b'{"type":{"kind":"i64"},"value":{"kind":"range","minimum":-8,"maximum":10}}\n'
                       if pair is None else ('{"type":{"kind":"i64"},"value":%d}\n' % pair[0]).encode())
                assert files=={"sample.json":value},(target,pair,scope,quota,files)
            else:
                assert not files,(target,pair,scope,quota,files)
            for p in out.glob("*.json"): p.unlink()
            count+=1
print(f"{count} three-input signed grouped receipts kept exact transitive extrema")
