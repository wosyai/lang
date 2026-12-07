"""Check exact scalar proofs in both ordinary modes, without building."""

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

ONE = "a >= 0 && a <= 100"
BOTH = ONE + " && b >= 0 && b <= 100"
VARIANTS = (
    ("a + 1", "a", ONE, "<=", 101, 100, ("a = 100",)),
    ("a * 100", "a", ONE, "<=", 10000, 9999, ("a = 100",)),
    ("a + b", "a,b", BOTH, "<=", 200, 199, ("a = 100", "b = 100")),
    ("a * 99 + b", "a,b", BOTH, "<=", 10000, 9999, ("a = 100", "b = 100")),
    ("a * b", "a,b", BOTH, "<=", 10000, 9999, ("a = 100", "b = 100")),
    ("a - b", "a,b", BOTH, ">=", -100, -99, ("a = 0", "b = 100")),
    ("a * b", "a,b", "a >= -3 && a <= 4 && b >= -5 && b <= 6",
     ">=", -20, -19, ("a = 4", "b = -5")),
)

checks = 0
for layout in ("native", "wasm-wasip1"):
    with tempfile.TemporaryDirectory(prefix="dev3-rectangular-scalar-") as directory:
        root = Path(directory)
        (root / "src").mkdir()
        (root / "wosy.toml").write_text(manifest.format(layout=layout), encoding="utf-8")
        for expression, args, guard, relation, extremum, wrong, entry in VARIANTS:
            signature = ",".join("i32" for _ in args.split(","))
            for body in (expression, f"i32 value = {expression}; value"):
                for bound in (extremum, wrong):
                    (root / "src/main.w").write_text(
                        f"%%start\ni32({signature}) compute = fn({args}) {{ {body} }};\n"
                        f"proof wanted for compute({args}) -> (out)\n"
                        f"    where ({guard}) ensures (out {relation} {bound}) {{}}\n%%end\n",
                        encoding="utf-8",
                    )
                    for scope in ((), ("--declared-package",), ("--main-flow-only",)):
                        outputs = []
                        for quota in ((), ("--all-errors",)):
                            result = subprocess.run(
                                [cli, "check", *scope, *quota], cwd=root, capture_output=True,
                                text=True, timeout=15,
                            )
                            outputs.append((result.returncode, result.stdout, result.stderr))
                            assert not (root / ".wosy/artifacts").exists(), "Check must not build"
                            checks += 1
                        assert outputs[0] == outputs[1], (layout, scope, body, bound, outputs)
                        code, stdout, stderr = outputs[0]
                        assert not stdout, outputs
                        if bound == extremum or scope == ("--main-flow-only",):
                            assert code == 0 and not stderr, (layout, scope, body, bound, outputs)
                        else:
                            assert code == 1 and "proof wanted" in stderr, outputs
                            assert f"symbolic call can return {extremum}" in stderr, outputs
                            assert all(item in stderr for item in entry), outputs
print(f"PASS {checks} rectangular scalar Check cases")
