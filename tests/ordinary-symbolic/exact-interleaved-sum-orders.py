"""Lexical signed order and sum restrictions preserve the same original relation in either order."""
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


def report(code, label):
    return f'{{ .stdout = ""; .stderr = "{label}"; .code = {code}; .files = []; }}'





bound=1<<33
outside=report(231,"OUTSIDE")
bad=report(232,"WRONG")
with tempfile.TemporaryDirectory(prefix="dev3-interleaved-sum-regions") as directory:
    root=Path(directory); (root/"src").mkdir(); count=0
    for backend,ty,orientation,positions in product(("native","wasm-wasip1"),("i64","u64","i128","u128"),
                                                   ("rise","fall"),("order-first","sum-first")):
        (root/"wosy.toml").write_text(manifest.format(output=backend))
        nonnegative="".join(f"core.narrow({name}>=0,{outside});core.narrow({name}<={2*bound},{outside});" for name in "abcd")
        declared=f"{ty} shared=b+c; {ty} first=a+shared; {ty} second=d+shared;"
        operator=">=" if orientation=="rise" else "<="
        comparison=f"core.narrow(d{operator}a,{outside});"
        required=f"core.narrow(first{operator}{bound},{outside});"
        cross=f"core.require(second{operator}{bound},{bad});"
        order= comparison + required if positions=="order-first" else required+comparison
        params=",".join([ty]*4)
        (root/"src/main.w").write_text(f"%%start\nunit({params}) analyze=fn(a,b,c,d) {{{nonnegative}{declared}{order}{cross}}};\n%%end")
        for scope,quota in product(((),("--main-flow-only",),("--declared-package",)),((),("--all-errors",))):
            run=subprocess.run([cli,"check",*scope,*quota],cwd=root,capture_output=True,timeout=15)
            assert (run.returncode,run.stdout,run.stderr)==(0,b"",b""),(backend,ty,orientation,positions,scope,quota,run)
            count+=1
print(f"{count} interleaved signed order and arithmetic Check cases agree")
