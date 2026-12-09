"""A Boolean guard can supply the same original arguments to a compound requirement."""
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
    return f'{{.stdout="";.stderr="{label}";.code={code};.files=[{{.path="number.json";.state=number;}},{{.path="enabled.json";.state=enabled;}}];}}'


with tempfile.TemporaryDirectory(prefix="dev3-boolean-integer-guard") as stage:
    n=0
    for target,ty,swap,refute in product(("native","wasm-wasip1"),("i8","i16","i64"),(False,True),(False,True)):
        root=Path(stage)/str(n)
        (root/"src").mkdir(parents=True)
        (root/"wosy.toml").write_text(manifest.format(output=target))
        types,formals=("bool,"+ty,"enabled,number") if swap else (ty+",bool","number,enabled")
        gate=f"allowed({formals})"
        claim="enabled && number>3" if refute else "enabled && number>2"
        (root/"src/main.w").write_text(f"""%%start
bool({types}) allowed = fn({formals}) {{
    if(enabled) {{ if(number>2) {{ true }} else {{ false }} }} else {{ false }}
}};
unit({types}) consumer = fn({formals}) {{
    if({gate}) {{
        core.require({claim},{output(233,"BOOLGUARD")});
    }} else {{
        if(enabled) {{ core.require(number<=2,{output(235,"OTHER")}); }};
    }};
}};
%%end""")
        for scope,quota in product(((),("--main-flow-only",),("--declared-package",)),((),("--max-errors","2"),("--all-errors",))):
            result=subprocess.run([cli,"check",*scope,*quota],cwd=root,capture_output=True,timeout=15)
            fail=refute and scope!=("--main-flow-only",)
            assert (result.returncode,result.stdout,result.stderr)==((233,b"",b"BOOLGUARD") if fail else (0,b"",b"")),(target,ty,swap,refute,scope,quota,result)
            dest=root/".wosy/outputs/check"
            states={f.stem:json.loads(f.read_text()) for f in dest.glob("*.json")}
            expected={"enabled":{"type":{"kind":"bool"},"value":True},"number":{"type":{"kind":ty},"value":3}} if fail else {}
            assert states==expected,(states,expected)
            for f in dest.glob("*.json"):f.unlink()
            n+=1
print(f"{n} compound requirements after mixed Boolean guards keep the original argument tuple")
