"""Bounded Check keeps namespace identity and the exact ordered authored prefix."""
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
for target, scalar, refute, prior, quota in product(
    ("native", "wasm-wasip1"), ("i8", "i16", "i32"), (False, True), (False, True),
    ((), ("--max-errors", "2"), ("--all-errors",)),
):
    prefix = 'core.require(false,{.stdout="";.stderr="PREFIX";.code=0;.files=[];});' if prior else ""
    with tempfile.TemporaryDirectory(prefix="dev3-qualified-startup-") as stage:
        root = Path(stage)
        (root / "src").mkdir()
        (root / "wosy.toml").write_text(manifest.format(output=target))
        (root / "src/calc.w").write_text(f"""%%start
            {scalar}({scalar}) pick = fn(value) {{ if (value >= 0) {{ 7 }} else {{ 4 }} }};
        %%end""")
        (root / "src/main.w").write_text(f"""%%start
            provider = namespace app "calc.w";
            {scalar}({scalar}) pick = fn(value) {{ value }};
            proof bound for provider.pick(entry) -> (out)
                where(entry>=0) ensures(out=={6 if refute else 7}) {{}}
            {prefix}
            {scalar} observed=provider.pick(3);
            {scalar} outside=provider.pick(-1);
            {scalar} decoy=pick(3);
            core.require(observed==7,{{.stdout="";.stderr="WRONG-PATH";.code=41;.files=[];}});
            core.require(outside==4,{{.stdout="";.stderr="WRONG-PATH";.code=41;.files=[];}});
            core.require(decoy==3,{{.stdout="";.stderr="WRONG-PATH";.code=41;.files=[];}});
        %%end""")
        result = subprocess.run([cli, "check", *quota], cwd=root, capture_output=True, timeout=20)
        visible = refute and (not prior or bool(quota))
        assert (result.returncode, result.stdout, b"WRONG-PATH" in result.stderr) == (
            int(refute), b"", False), (target, scalar, refute, prior, quota, result)
        assert result.stderr.startswith(b"PREFIX") == prior, result
        assert result.stderr.count(b"proof obligation failed") == int(visible), result
        assert (b"call returned 7" in result.stderr) == visible, result
        assert not list((root / ".wosy/outputs/check").glob("*")), result
        count += 1
print(f"{count} qualified startup checks preserve owner, the value outside the guard, and report prefixes")
