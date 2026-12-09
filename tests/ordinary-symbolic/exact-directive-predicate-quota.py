"""A pure Bool predicate is a symbolic observation, not a runtime activation."""
from itertools import product
from pathlib import Path
import subprocess
import sys
import tempfile

cli = Path(sys.argv[1]).resolve(strict=True)
manifest = """[package]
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


for target, scalar, predicate, quota in product(
    ("native","wasm-wasip1"), ("i8","u16","i64"), ("unary","fixed","require","separate-paths"),
    ((),("--max-errors","2"),("--all-errors",)),
):
    declaration=f"bool({scalar}) admitted=fn(value) {{ if(value<4) {{true}} else {{false}} }};"
    operation="narrow"
    args="value"
    assertion="value<=2"
    branch=""
    if predicate=="fixed":
        declaration=(f"bool(bool,{scalar}) admitted=fn(enabled,value) {{ "
            "if(enabled) { if(value<4) {true} else {false} } else {false} };")
        args="true,value"
    elif predicate=="require":
        operation="require"
        assertion="value<=2"
    elif predicate=="separate-paths":
        branch='if(value==5) { core.require(true,{.stdout="";.stderr="";.code=50;.files=[];}); };'
    with tempfile.TemporaryDirectory(prefix="wosy-check-directive-predicate-") as temporary:
        root=Path(temporary)
        (root/"src").mkdir()
        (root/"wosy.toml").write_text(manifest.format(output=target))
        (root/"src/main.w").write_text(f"""%%start
            {declaration}
            unit({scalar}) check = fn(value) {{
                {branch}
                core.{operation}(admitted({args}),
                                 {{.stdout="";.stderr="PREDICATE";.code=51;.files=[];}});
                core.require({assertion},{{.stdout="";.stderr="LATER";.code=52;.files=[];}});
            }};
        %%end""")
        result=subprocess.run([cli,"check",*quota],cwd=root,capture_output=True,timeout=20)
        expected=(51,b"",b"PREDICATELATER" if quota else b"PREDICATE") if predicate in ("require","separate-paths") else (52,b"",b"LATER")
        assert (result.returncode,result.stdout,result.stderr)==expected, (target,scalar,predicate,quota,result)

print("72 pure predicate checks preserve Narrow and Require behavior across report limits")
