"""Reached authored case proofs with bounded ordinary reporting and capped ordinary paths share their live call histories."""
from itertools import product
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




def source(ty, nested, refute, prior):
    threshold=11 if refute and not nested else 10
    cap=("if (x > 12) { core.show(out == 10); }"
         + ("else { core.show(out < 10); core.show(out == 8); }" if refute else
            "else { core.show(out <= 10); core.show(out == 10); }")) if nested else "core.show(out == 10);"
    cut='core.require(false, {.stdout="";.stderr="PREFIX";.code=0;.files=[];});' if prior else ""
    return f"""%%start
{ty}({ty}) clamp=fn(value) {{if(value>10) {{10}} else {{value}}}};
proof bounds for clamp(x)->(out) ensures(out<=10) {{
    if(x>{threshold}) {{{cap}}}
    else {{core.show(out==core.old(x));}}
}}
{cut}
{ty} low=clamp(6);
{ty} high=clamp(11);
core.require(low==6, {{.stdout="";.stderr="LOW";.code=60;.files=[];}});
core.require(high==10, {{.stdout="";.stderr="HIGH";.code=61;.files=[];}});
%%end"""


with tempfile.TemporaryDirectory(prefix="dev3-reached-authored-cases") as stage:
    count=0
    for target,ty,nested,refute,prior,scope,quota in product(("native","wasm-wasip1"),("u8","u32","i16"),
            (False,True),(False,True),(False,True),((),("--main-flow-only",),("--declared-package",)),
            ((),("--max-errors","2"),("--all-errors",))):
        root=Path(stage)/str(count)
        (root/"src").mkdir(parents=True)
        (root/"wosy.toml").write_text(manifest.format(output=target))
        (root/"src/main.w").write_text(source(ty,nested,refute,prior))
        actual=subprocess.run([cli,"check",*scope,*quota],cwd=root,capture_output=True,timeout=20)
        assert actual.returncode==int(refute) and not actual.stdout,(target,ty,nested,refute,prior,scope,quota,actual)
        assert actual.stderr.startswith(b"PREFIX")==prior,actual
        assert actual.stderr.count(b"proof obligation failed")==int(refute and (not prior or bool(quota))),actual
        if refute and (not prior or quota):
            assert b"applicable call" in actual.stderr and b"11" in actual.stderr,actual
        assert not list((root/".wosy/outputs/check").glob("*")),actual
        count+=1
print(f"{count} reached case proofs preserve their typed branches and authored output budgets")
