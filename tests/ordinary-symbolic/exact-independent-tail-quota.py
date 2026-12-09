"""An independently checked scalar validates its real tail call without exposing a return."""
import json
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


for target, scalar, mode, quota in product(
    ("native","wasm-wasip1"), ("i8","i16","i64"), ("refute","proved"),
    ((),("--max-errors","2"),("--all-errors",)),
):
    directive="require" if mode=="refute" else "narrow"
    predicate="entry>=0" if mode=="refute" else "entry==3"
    with tempfile.TemporaryDirectory(prefix="wosy-check-symbolic-tail-") as temporary:
        root=Path(temporary)
        (root/"src").mkdir()
        (root/"wosy.toml").write_text(manifest.format(output=target))
        (root/"src/main.w").write_text(f"""%%start
            {scalar}({scalar}) choose = fn(entry) {{ if(entry<0) {{9}} else {{entry}} }};
            {scalar}({scalar}) forward = fn(entry) {{
                core.{directive}({predicate},{{.stdout="";.stderr="ROOT";.code=53;
                    .files=[{{.path="argument.json";.state=entry;}}];}});
                choose(entry)
            }};
        %%end""")
        result=subprocess.run([cli,"check",*quota],cwd=root,capture_output=True,timeout=20)
        expected=(53,b"",b"ROOT") if mode=="refute" else (0,b"",b"")
        assert (result.returncode,result.stdout,result.stderr)==expected, (target,scalar,mode,quota,result)
        artifact=root/".wosy/outputs/check/argument.json"
        if mode=="refute":
            low={"i8":-128,"i16":-32768,"i64":-(2**63)}[scalar]
            assert json.loads(artifact.read_text())=={"type":{"kind":scalar},
                "value":{"kind":"range","minimum":low,"maximum":-1}}
        else:
            assert not artifact.exists()

print("36 integer tail roots honor the authored checker results before returning")
