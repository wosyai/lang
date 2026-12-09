"""Qualified scalar, literal, product and array proof receivers share a bounded Check."""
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
for target, integer, refute, quota in product(
    ("native", "wasm-wasip1"), ("u8", "u16", "u32"), (False, True),
    ((), ("--max-errors", "2"), ("--all-errors",)),
):
    with tempfile.TemporaryDirectory(prefix="dev3-qualified-mixed-") as stage:
        root = Path(stage)
        (root / "src").mkdir()
        (root / "wosy.toml").write_text(manifest.format(output=target))
        (root / "src/calc.w").write_text(f"""%%start
            bool(bool) ready = fn(value) {{ value }};
            char(char) glyph = fn(value) {{ value }};
            ({integer},bool)({integer}) pair = fn(value) {{ value, true }};
            {integer}[2]({integer}) cells = fn(value) {{ [value,7] }};
            proof local_cell for cells(entry)->(items) where(entry==3)
                forall (u64 index where index==1) ensures(items[index]=={8 if refute else 7}) {{}}
        %%end""")
        (root / "src/main.w").write_text(f"""%%start
            imported = namespace app "calc.w";
            proof ready_value for imported.ready(entry)->(out) where(entry)
                ensures(out) {{core.show({"!out" if refute else "out"});}}
            proof glyph_value for imported.glyph(entry)->(out) where(entry=='β')
                ensures(out{"!=" if refute else "=="}'β') {{}}
            proof pair_value for imported.pair(entry)->(number,ok) where(entry==3)
                ensures(ok && number=={2 if refute else 3}) {{}}
            proof imported_cell for imported.cells(entry)->(items) where(entry==3)
                forall (u64 index where index==0) ensures(items[index]=={4 if refute else 3}) {{}}
            bool yes=imported.ready(true);
            char selected=imported.glyph('β');
            {integer} count,bool good=imported.pair(3);
            {integer}[2] values=imported.cells(count);
            {integer} captured=values[0];
            core.require(yes,{{.stdout="";.stderr="BOOL";.code=41;.files=[];}});
            core.require(good,{{.stdout="";.stderr="PAIR";.code=42;.files=[];}});
            core.require(captured==3,{{.stdout="";.stderr="ARRAY";.code=43;.files=[];}});
        %%end""")
        result = subprocess.run([cli, "check", *quota], cwd=root, capture_output=True, timeout=20)
        assert (result.returncode,result.stdout) == (int(refute),b""), (target,integer,refute,quota,result)
        failures = result.stderr.split(b"error: proof obligation failed")[1:]
        assert len(failures) == (0 if not refute else 5 if "--all-errors" in quota else 2 if quota else 1), result
        assert all(b"src/main.w" in report and b"src/calc.w" in report for report in failures), result
        if refute and "--all-errors" in quota:
            assert b"proof local_cell" in result.stderr and b"proof imported_cell" in result.stderr, result
        assert b"symbolic call" not in result.stderr, result
        assert not list((root / ".wosy/outputs/check").glob("*")), result
        count += 1
print(f"{count} qualified mixed proof checks preserve typed source receipts and report caps")
