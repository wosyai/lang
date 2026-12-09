"""A direct Boolean guard preserves a lexical parameter returned by its callee."""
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


def output(code, label):
    return f'{{.stdout="";.stderr="{label}";.code={code};.files=[{{.path="flag.json";.state=flag;}}];}}'


with tempfile.TemporaryDirectory(prefix="dev3-direct-return-boolean-guard") as stage:
    n=0
    for target,invert,refute in product(("native","wasm-wasip1"),(False,True),(False,True)):
        root=Path(stage)/str(n)
        (root/"src").mkdir(parents=True)
        (root/"wosy.toml").write_text(manifest.format(output=target))
        gate="!echo(flag)" if invert else "echo(flag)"
        positive="!flag" if invert else "flag"
        negative="flag" if invert else "!flag"
        chosen=negative if refute else positive
        (root/"src/main.w").write_text(f"""%%start
bool(bool) echo = fn(flag) {{ flag }};
unit(bool) consumer = fn(flag) {{
    if({gate}) {{ core.require({chosen},{output(234,"GUARD")}); }}
    else {{ core.require({negative},{output(235,"OTHER")}); }};
}};
%%end""")
        for scope,quota in product(((),("--main-flow-only",),("--declared-package",)),((),("--max-errors","2"),("--all-errors",))):
            result=subprocess.run([cli,"check",*scope,*quota],cwd=root,capture_output=True,timeout=15)
            fail=refute and scope!=("--main-flow-only",)
            assert (result.returncode,result.stdout,result.stderr)==((234,b"",b"GUARD") if fail else (0,b"",b"")),(target,invert,refute,scope,quota,result)
            dest=root/".wosy/outputs/check"
            states={f.stem:json.loads(f.read_text()) for f in dest.glob("*.json")}
            expected={"flag":{"type":{"kind":"bool"},"value":not invert}} if fail else {}
            assert states==expected,(states,expected)
            for f in dest.glob("*.json"): f.unlink()
            n+=1
print(f"{n} direct return Bool guards retain their original lexical value")
