"""Exercise reflected and scaled symbolic integer thresholds with exact terminal decisions."""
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




cap = 1 << 55
compiled = 0
with tempfile.TemporaryDirectory(prefix="dev3-signed-scaled-threshold") as directory:
    root = Path(directory)
    (root/"src").mkdir()
    for target, ty, scale, ceiling in product(("native", "wasm-wasip1"), ("i64","i128"),
                                              (-7,-2,2,7), (-15,-7,-3,-1,0,1,3,7,15)):
        maximum = ceiling//abs(scale)
        near_negative = abs(scale) * maximum
        assert near_negative <= ceiling < near_negative + abs(scale)
        parameter_constraint = f"input >= {-maximum}" if scale < 0 else f"input <= {maximum}"
        denied = report(219,"INCORRECT")
        disagree = report(218,"NEGATED")
        text = f"""%%start
unit({ty}) check_value = fn(input) {{
    core.narrow(input >= {-cap}, {denied});
    core.narrow(input <= {cap}, {denied});
    {ty} scaled = input * {scale};
    core.narrow(scaled <= {ceiling}, {denied});
    core.require({parameter_constraint}, {denied});
    core.require(scaled > {ceiling}, {disagree});
}};
%%end"""
        (root/"wosy.toml").write_text(manifest.format(output=target))
        (root/"src/main.w").write_text(text)
        for quota in ((), ("--all-errors",)):
            proc = subprocess.run([cli,"check",*quota],cwd=root,capture_output=True,timeout=15)
            assert (proc.returncode,proc.stdout,proc.stderr) == (218,b"",b"NEGATED"), (target,ty,scale,ceiling,proc)
            compiled += 1
print(f"{compiled} exact signed affine parity/floor continuation checks")
