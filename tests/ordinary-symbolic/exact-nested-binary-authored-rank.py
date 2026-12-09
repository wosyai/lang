"""A verified binary named rank produces the typed result at the actual nested call."""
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

count = 0
for target, signed, unsigned, fail, prior, depth, scope, quota in product(
    ("native", "wasm-wasip1"), ("i8", "i16"), ("u8", "u16"),
    (False, True), (False, True), (1, 2),
    ((), ("--main-flow-only",), ("--declared-package",)),
    ((), ("--max-errors", "2"), ("--all-errors",)),
):
    prefix = 'core.require(false,{.stdout="";.stderr="PREFIX";.code=0;.files=[];});' if prior else ""
    relay = f"unit({signed},{unsigned}) relay=fn(p,s){{check_rank(p,s);}};" if depth==2 else ""
    reached = "relay" if depth==2 else "check_rank"
    program = f"""%%start
    {unsigned}({signed},{unsigned}) descend = fn(page,slot) {{
        if (page > 0) {{
            if (slot < 3) {{ descend(page - 1,slot + 1) }} else {{ descend(page - 1,0) }}
        }} else {{ if (slot > 1) {{ descend(0,slot - 2) }} else {{ 7 }} }}
    }};
    proof rank for descend(p,s) -> (out)
        where (p >= 0 && p <= 4 && s <= 3) ensures (out == 7) decreases (p,s) {{
        if (p > 0) {{
            if (s < 3) {{ core.use(rank(p - 1,s + 1)); }} else {{ core.use(rank(p - 1,0)); }}
        }} else {{ if (s > 1) {{ core.use(rank(0,s - 2)); }} else {{ core.show(out == 7); }} }}
    }}
    unit({signed},{unsigned}) check_rank=fn(page,slot){{
        {unsigned} returned = descend(page,slot);
        core.require(returned == {8 if fail else 7},{{.stdout="";.stderr="RETURN";.code=0;.files=[];}});
    }};
    {relay}
    {prefix}
    {reached}(4,2);
    %%end"""
    with tempfile.TemporaryDirectory(prefix="dev3-nested-binary-rank") as stage:
        root = Path(stage)
        (root / "src").mkdir()
        (root / "src/main.w").write_text(program)
        (root / "wosy.toml").write_text(manifest.format(output=target))
        result = subprocess.run([cli, "check", *scope, *quota], cwd=root, capture_output=True, timeout=20)
        expected = ((b"PREFIX" if prior else b"") +
                    (b"RETURN" if fail and (not prior or quota) else b""))
        assert (result.returncode, result.stdout, result.stderr) == (0, b"", expected), (
            target, signed, unsigned, fail, prior, depth, scope, quota, result
        )
        assert not list((root / ".wosy/outputs/check").glob("*")), result
        count += 1
print(f"{count} nested two-axis named rank checks retain source-ordered reports and typed output")
