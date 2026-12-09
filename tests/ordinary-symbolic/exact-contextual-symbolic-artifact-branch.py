"""An independent typed artifact entry must prove its original relative contextual branch."""
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

cli = Path(sys.argv[1]).resolve(strict=True)
fixtures = Path(__file__).resolve().parent.parent / "fixtures"
source = """%%start
unit(u8) audit = fn(initial) {
    u8 core.context.amount = initial;
    u8 original = core.context.amount;
    core.context.amount = core.context.amount + 3;
    u8 current = core.context.amount;
    if (current != original + 3) { core.system_panic(); };
    core.require(current == original, {.stdout="";.stderr="CHECK-ONLY";.code=76;.files=[];});
};
audit(9);
%%end
"""

seed = '    u8 core.context.amount = initial;'
restriction = ('    core.narrow(initial<=252,{.stdout="";.stderr="INPUT-DOMAIN";.code=78;.files=[];});\n' + seed)
for target, template in (
    ("native", fixtures / "build/scalar_integer_literal_negative_boundaries/project"),
    ("wasm-wasip1", fixtures / "runtime_stdio/project"),
):
    for operand, valid in (("original + 3", True), ("(original + 3)", True), ("original + 2", False)):
        for quota, expected_calls in (((), 1), (("--max-errors", "2"), 2), (("--all-errors",), 2)):
            with tempfile.TemporaryDirectory(prefix="dev3-context-opaque-entry-") as td:
                root = Path(td)
                (root / "src").mkdir()
                shutil.copytree(template / "scripts", root / "scripts")
                config = root / "wosy.toml"
                source_manifest = (template / "wosy.toml").read_text().replace('[dependencies.std]\npath = "stdlib"\n', "")
                if "source_root =" not in source_manifest:
                    source_manifest = source_manifest.replace('[package]\n', '[package]\nsource_root = "src"\n', 1)
                config.write_text(source_manifest)
                (root / "src/main.w").write_text(source.replace(seed, restriction).replace("original + 3", operand))
                out = subprocess.run([cli, "check", *quota], cwd=root, capture_output=True, timeout=20)
                expected = (76, b"", b"CHECK-ONLY" * expected_calls) if valid else (0, b"", b"")
                assert (out.returncode, out.stdout, out.stderr) == expected, (target, operand, quota, out)
                assert not list(root.rglob("artifact-manifest.json")), out
print("18 exact checks include and distinguish actual and independent symbolic artifact entries")
