"""A Bool-returning root must check the statements reached through a staged Bool value."""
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


for target, scalar, verdict, quota in product(
    ("native","wasm-wasip1"), ("i8","u16","i64"), ("correct","refute"),
    ((),("--max-errors","2"),("--all-errors",)),
):
    admitted = 3 if verdict=="correct" else 2
    with tempfile.TemporaryDirectory(prefix="wosy-check-bound-bool-root-") as temporary:
        root=Path(temporary)
        (root/"src").mkdir()
        (root/"wosy.toml").write_text(manifest.format(output=target))
        (root/"src/main.w").write_text(f"""%%start
            bool({scalar}) selected=fn(entry) {{if(entry<4) {{true}} else {{false}}}};
            bool({scalar}) verify=fn(entry) {{
                bool result=selected(entry);
                if(result) {{
                    core.require(entry<={admitted},{{.stdout="";.stderr="ROOT";.code=55;.files=[];}});
                }};
                result
            }};
        %%end""")
        result=subprocess.run([cli,"check",*quota],cwd=root,capture_output=True,timeout=20)
        expected=(0,b"",b"") if verdict=="correct" else (55,b"",b"ROOT")
        assert (result.returncode,result.stdout,result.stderr)==expected, (target,scalar,verdict,quota,result)

print("36 independently checked Bool roots follow their actual guard")
