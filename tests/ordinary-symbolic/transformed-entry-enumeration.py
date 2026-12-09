"""Validate typed transformed-entry proofs and their exact symbolic witnesses."""

from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess
import sys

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
default_profile = "dev"
[targets.app.artifacts.main]
artifact = "RuntimeStdio"
[targets.app.artifacts.main.profiles.dev]
backend = "llvm"
output = "{layout}"
builder = "never"
run_runner = "never"
[targets.app.profiles.dev]
main_artifact = "main"
"""
from operator import eq, ne, le, ge, lt
from itertools import product

domain = "a >= -4 && a <= 4 && b >= -4 && b <= 4"
guards = (
    ("a <= b", le),
    ("a < b", lt),
    ("a == b", eq),
    ("a != b", ne),
)
expressions = (
    ("a+(b-b)", lambda a,b: a),
    ("b-a", lambda a,b: b-a),
    ("a+b", lambda a,b: a+b),
)
transforms = (
    ("core.old(b)+2", lambda b: b+2),
    ("core.old(b)-1", lambda b: b-1),
    ("2+core.old(b)", lambda b: b+2),
    ("3-core.old(b)", lambda b: 3-b),
)
compare = (("<=", le), (">=", ge), ("==", eq), ("!=", ne))
count = 0
for layout in ("native", "wasm-wasip1"):
    with TemporaryDirectory(prefix="wosy-transformed-entry-enumeration-") as directory:
        root = Path(directory)
        (root / "src").mkdir()
        (root / "wosy.toml").write_text(manifest.format(layout=layout), encoding="utf-8")
        for (guard, admit), (recipe, returned), (bound, rhs), (operator, relation) in product(
            guards, expressions, transforms, compare
        ):
            counterexamples = {
                returned(a,b) for a,b in product(range(-4, 5), repeat=2)
                if admit(a,b) and not relation(returned(a,b), rhs(b))
            }
            (root / "src/main.w").write_text(
                f"""%%start
i32(i32,i32) math = fn(a,b) {{ {recipe} }};
proof transformed_inputs for math(a,b) -> (out)
    where ({guard} && {domain}) ensures (out {operator} {bound}) {{}}
%%end
""", encoding="utf-8",
            )
            results = []
            for quota in ((), ("--all-errors",)):
                result = subprocess.run([cli, "check", "--declared-package", *quota], cwd=root,
                                        capture_output=True, text=True, timeout=15)
                results.append((result.returncode,result.stdout,result.stderr))
                assert not list(root.rglob(".wosy/artifacts"))
                count += 1
            label = (layout, guard, recipe, bound, operator, counterexamples, results)
            assert results[0] == results[1], label
            code, stdout, errors = results[0]
            if counterexamples:
                assert code == 1 and not stdout and "proof transformed_inputs" in errors, label
                import re
                witness = re.search(r"can return (-?\d+)\b", errors)
                coordinate = re.search(r"symbolic call entry: a = (-?\d+), b = (-?\d+)\b", errors)
                assert witness is not None and coordinate is not None, label
                a,b = map(int, coordinate.groups())
                actual = int(witness[1])
                assert -4 <= a <= 4 and -4 <= b <= 4 and admit(a,b), label
                assert returned(a,b) == actual and not relation(actual, rhs(b)), label
            else:
                assert (code, stdout, errors) == (0, "", ""), label
print(f"PASS {count} transformed-entry checks against complete finite enumeration")
