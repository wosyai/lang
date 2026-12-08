"""Dormant contextual proofs have no ordinary diagnostic quota path."""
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


with tempfile.TemporaryDirectory(prefix="dev3-dormant-contextual-proof") as stage:
    n=0
    for target,ty,initial,changed,refute,scope in product(("native","wasm-wasip1"),("u8","u16"),(11,29),(2,7),(False,True),((),("--main-flow-only",),("--declared-package",))):
        root=Path(stage)/str(n)
        (root/"src").mkdir(parents=True)
        (root/"wosy.toml").write_text(manifest.format(output=target))
        (root/"src/main.w").write_text(f"""%%start
unit() type_provider=fn {{
    {ty} core.context.credit=3;
    if(core.context.credit==3) {{}};
}};
unit() update=fn {{
    if(core.context.credit=={initial}) {{ core.context.credit={changed if refute else initial}; }};
}};
proof preserved for update()->(null)
    ensures(core.context.credit==core.old(core.context.credit)+0) {{}}
%%end""")
        result=lambda *flags: subprocess.run([cli,"check",*scope,*flags],cwd=root,capture_output=True,timeout=15)
        reference=result("--all-errors")
        expected=refute and scope!=("--main-flow-only",)
        assert reference.returncode==int(expected),(target,ty,refute,scope,reference)
        if expected:
            assert b"proof obligation failed" in reference.stderr and f"contextual value at entry: {initial}; at exit: {changed}".encode() in reference.stderr,reference
        for flags in ((),("--max-errors","2")):
            actual=result(*flags)
            assert (actual.returncode,actual.stdout,actual.stderr)==(reference.returncode,reference.stdout,reference.stderr),(target,ty,refute,scope,flags,actual)
        n+=3
print(f"{n} contextual theorem checks agree in all quota modes without a startup call")
