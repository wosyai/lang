"""An authenticated qualified call observes only its own checked extent."""
from itertools import product
import json
from pathlib import Path
import subprocess
import sys
import tempfile

cli = Path(sys.argv[1]).resolve(strict=True)
manifest = """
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
"""


def report(code, label):
    return f'{{ .stdout = ""; .stderr = "{label}"; .code = {code}; .files = []; }}'





outside=report(241,"OUTSIDE")
failed=report(242,"UNEXPECTED")
counter=report(243,"OBSERVED").replace(".files = []",'.files = [{ .path = "extent.json"; .state = observed; }]')
with tempfile.TemporaryDirectory(prefix="dev3-qualified-extent") as directory:
    count=0
    for target,layout,style,witness in product(("native","wasm-wasip1"),("sibling","dependency"),
                                               ("inline","named"),(False,True)):
        # Keep unrelated source layouts in independent projects. The check
        # receives only this layout, not artifacts from an earlier fixture.
        root=Path(directory)/str(count)
        (root/"src").mkdir(parents=True)
        (root/"shape"/"src").mkdir(parents=True)
        deps='\n[dependencies.shape]\npath="shape"\n' if layout=="dependency" else ""
        (root/"wosy.toml").write_text(manifest.format(output=target)+deps)
        module=root/"src"/"meter.w"
        if layout=="dependency":
            module=root/"shape"/"src"/"main.w"
            (root/"shape"/"wosy.toml").write_text(manifest.format(output=target).replace('name = "app"','name = "shape"'))
        caps="".join(f"core.narrow({v}<=32,{outside});" for v in "abc")
        known=f"u64 partial=b+c;u64 expected=a+partial;core.narrow(expected>=1,{outside});"
        expression="a+(b+c)" if style=="inline" else "expected"
        check=f"i8[{expression}] object; u64 observed=core.array_len(&object);core.require(observed==expected,{failed});"
        if witness: check+=f"core.require(observed>=10,{counter});"
        module.write_text(f"%%start\nunit(u64,u64,u64) audit=fn(a,b,c) {{{caps}{known}{check}}};\n%%end")
        path='shape "main.w"' if layout=="dependency" else 'app "meter.w"'
        (root/"src"/"main.w").write_text(f"%%start\nmeter=namespace {path}; meter.audit(1,2,3);\n%%end")
        for scope,quota in product(((),("--main-flow-only",),("--declared-package",)),
                                  ((),("--max-errors","2"),("--all-errors",))):
            result=subprocess.run([cli,"check",*scope,*quota],cwd=root,capture_output=True,timeout=18)
            expected=(243,b"",b"OBSERVED") if witness else (0,b"",b"")
            assert (result.returncode,result.stdout,result.stderr)==expected,(target,layout,style,witness,scope,quota,result)
            out=root/".wosy/outputs/check"
            files={item.stem:json.loads(item.read_text()) for item in out.glob("*.json")}
            assert files==({"extent":{"type":{"kind":"u64"},"value":6}} if witness else {}),files
            for item in out.glob("*.json"):item.unlink()
            count+=1
print(f"{count} reached qualified extent assertions use their provider's original typed values")
