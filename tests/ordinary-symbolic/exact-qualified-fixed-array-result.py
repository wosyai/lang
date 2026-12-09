"""Follow actual qualified selection without importing a dependency's arbitrary roots."""
from itertools import product
import json
from pathlib import Path
import subprocess
import sys
import tempfile

cli = Path(sys.argv[1]).resolve(strict=True)
manifest = Path(__file__).with_name("exact-local-array-cells-quota.py").read_text().split('manifest = """', 1)[1].split('"""', 1)[0]
count = 0
for target, layout, depth, negated, mode, quota in product(
    ("native", "wasm-wasip1"), ("sibling", "dependency"), (1, 68), (False, True),
    ((), ("--main-flow-only",), ("--declared-package",)),
    ((), ("--max-errors", "2"), ("--all-errors",)),
):
    names = ["f"+chr(97+i//26)+chr(97+i%26) for i in range(depth)]
    last = names[-1]
    declarations = ["i8[2](i8) faa = fn(n) { [n,9] };"]
    declarations.extend(f"i8[2](i8) {a} = fn(n) {{ i8[2] out={b}(n); out }};" for a,b in zip(names[1:], names))
    provider = "%%start\n" + "\n".join(declarations) + "\n%%end"
    op = "!=" if negated else "=="
    report = '{.stdout="";.stderr="QUALIFIED-CELL";.code=76;.files=[{.path="cell.json";.state=cell;}];}'
    with tempfile.TemporaryDirectory(prefix="dev3-qualified-array-result-") as directory:
        root = Path(directory)
        (root / "src").mkdir()
        config = manifest.format(output=target)
        if layout == "dependency":
            dependency = root / "provider"
            (dependency / "src").mkdir(parents=True)
            (dependency / "wosy.toml").write_text(config.replace('name = "app"', 'name = "provider"'))
            (dependency / "src/main.w").write_text(provider)
            config += '\n[dependencies.provider]\npath="provider"\n'
            imported = 'provider "main.w"'
        else:
            (root / "src/provider.w").write_text(provider)
            imported = 'app "provider.w"'
        (root / "wosy.toml").write_text(config)
        (root / "src/main.w").write_text(f"""%%start
data=namespace {imported};
i8[2] result=data.{last}(7);
i8 cell=result[1];
core.require(cell{op}9,{report});
%%end""")
        result = subprocess.run([cli, "check", *mode, *quota], cwd=root, capture_output=True, timeout=20)
        expected = (76, b"", b"QUALIFIED-CELL") if negated else (0, b"", b"")
        assert (result.returncode, result.stdout, result.stderr) == expected, (target, layout, depth, mode, quota, result)
        file = root / ".wosy/outputs/check/cell.json"
        assert file.is_file() == negated
        if negated:
            assert json.loads(file.read_text()) == {"type":{"kind":"i8"},"value":9}, result
        assert not list(root.rglob("artifact-manifest.json")), result
        count += 1
print(f"{count} actual qualified fixed-array results remain in their selected source")
