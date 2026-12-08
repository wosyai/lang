"""Citations use the exact returned scalar and their actual entry tuple."""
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
for target, scalar, body_shape, refute, prior, quota in product(
    ("native", "wasm-wasip1"), ("i8", "i16"), ("unary", "pair"),
    (False, True), (False, True), ((), ("--max-errors", "2"), ("--all-errors",)),
):
    prefix = 'core.require(false,{.stdout="";.stderr="PREFIX";.code=0;.files=[];});' if prior else ""
    types, inputs, args, point, transport = (scalar, "value", "entry", "7", "value")
    if body_shape == "pair":
        types, inputs, args, point, transport = f"{scalar},{scalar}", "tag,value", "tag,entry", "3,7", "tag,value"
    bound = 6 if refute else 7
    condition = "tag>=0" if body_shape == "pair" else "value>=0"
    program = f"""%%start
    {scalar}({types}) leaf=fn({inputs}) {{if({condition}) {{value}} else {{4}}}};
    {scalar}({types}) relay=fn({inputs}) {{{scalar} captured=leaf({transport});captured}};
    {scalar}({types}) outer=fn({inputs}) {{{scalar} captured=relay({transport});captured}};
    proof middle for relay({args})->(out) where(entry>=7) ensures(out<=8) {{core.use(terminal({args}));}}
    proof terminal for relay({args})->(out) where(entry==7) ensures(out<={bound}) {{}}
    proof outer_bound for outer({args})->(out) where(entry==7) ensures(out==7) {{}}
    {prefix}
    {scalar} observed=outer({point});
    %%end"""
    # The middle theorem's broader guard doesn't justify the citation in
    # general; this setup only checks the authenticated reached point.
    with tempfile.TemporaryDirectory(prefix="dev3-reached-citation") as stage:
        root = Path(stage)
        (root / "src").mkdir()
        (root / "src/main.w").write_text(program)
        (root / "wosy.toml").write_text(manifest.format(output=target))
        result = subprocess.run([cli, "check", *quota], cwd=root, capture_output=True, timeout=20)
        assert (result.returncode, result.stdout, result.stderr.startswith(b"PREFIX")) == (
            int(refute), b"", prior), (target, scalar, body_shape, refute, prior, quota, result)
        assert result.stderr.count(b"proof obligation failed") == int(refute and (bool(quota) or not prior)), result
        assert not list((root / ".wosy/outputs/check").glob("*")), result
        count += 1
print(f"{count} reached citation checks preserve their actual entry tuples and report budgets")
