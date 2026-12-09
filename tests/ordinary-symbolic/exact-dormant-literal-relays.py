"""Dormant transparently forwarded Boolean and character theorems and capped ordinary paths share their live call histories."""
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




def source(ty, literal, refuted, relays):
    op="!=" if refuted else "=="
    declarations="\n".join(f"{ty}({ty}) relay{n}=fn(input) {{identity(input)}};" for n in range(relays))
    return f"""%%start
{ty}({ty}) identity=fn(input) {{input}};
proof selected for identity(entry)->(out) where(entry=={literal}) ensures(out{op}{literal}) {{}}
{declarations}
%%end"""


with tempfile.TemporaryDirectory(prefix="dev3-dormant-literal-relay") as stage:
    count=0
    for target,(ty,literal),refuted,relays,scope,quota in product(("native","wasm-wasip1"),
            (("bool","true"),("bool","false"),("char","'β'"),("char","'🦀'")),
            (False,True),(1,3),((),("--main-flow-only",),("--declared-package",)),
            ((),("--max-errors","2"),("--all-errors",))):
        root=Path(stage)/str(count)
        (root/"src").mkdir(parents=True)
        (root/"wosy.toml").write_text(manifest.format(output=target))
        (root/"src/main.w").write_text(source(ty,literal,refuted,relays))
        actual=subprocess.run([cli,"check",*scope,*quota],cwd=root,capture_output=True,timeout=20)
        active=refuted and scope!=("--main-flow-only",)
        assert actual.returncode==int(active) and not actual.stdout,(target,ty,literal,refuted,relays,scope,quota,actual)
        if active:
            assert b"proof obligation failed" in actual.stderr and b"symbolic call" in actual.stderr,actual
        else:
            assert not actual.stderr,actual
        assert not list((root/".wosy/outputs/check").glob("*")),actual
        count+=1
print(f"{count} dormant Boolean and character relay checks honor exact roots and proof coverage")
