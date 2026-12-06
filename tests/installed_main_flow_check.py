"""Public CLI smoke test for a staged release (does not prove cache hits)."""
import subprocess
import sys
import tempfile
from pathlib import Path


MANIFEST = """
[package]
name = "app"
default_target = "app"
[comments]
categories = ["WHY"]
[builders.nominal]
command = ["fixture-must-not-build"]
toolchain_identity = "source-only fixture"
[runners.nominal]
command = ["fixture-must-not-run"]
[targets.app]
root = "main.w"
[targets.app.artifacts.main]
artifact = "Main"
[targets.app.artifacts.main.profiles.dev]
backend = "llvm"
output = "native"
builder = "nominal"
run_runner = "nominal"
[targets.app.artifacts.main.profiles.wasm]
backend = "llvm"
output = "wasm-wasip1"
builder = "nominal"
run_runner = "nominal"
[targets.app.profiles.dev]
main_artifact = "main"
[targets.app.profiles.wasm]
main_artifact = "main"
"""
MAIN = '%%start\nlib = namespace app "library.w";\n%%end\n'
LEAF = '%%start\ncore.require(ALLOWED, { .stdout = "changed"; .stderr = ""; .code = 19; .files = []; });\n%%end\n'


def fixture(root, allowed):
    root.mkdir()
    (root / "wosy.toml").write_text(MANIFEST, encoding="utf-8")
    (root / "main.w").write_text(MAIN, encoding="utf-8")
    (root / "library.w").write_text(LEAF.replace("ALLOWED", allowed), encoding="utf-8")


def check(binary, project, profile):
    result = subprocess.run(
        [binary, "check", "app", "--profile", profile, "--main-flow-only", "--all-errors"],
        cwd=project, capture_output=True, timeout=30,
    )
    return result.returncode, result.stdout, result.stderr


def main(path):
    binary = Path(path).absolute()
    for profile in ("dev", "wasm"):
        with tempfile.TemporaryDirectory(prefix="wosy-installed-check-") as work:
            warm, cold = [Path(work) / n for n in ("warm", "independent")]
            fixture(warm, "true")
            fixture(cold, "false")
            a = check(binary, warm, profile)
            b = check(binary, warm, profile)
            assert a == b and a[0] == 0, (profile, a, b)
            (warm / "library.w").write_text(LEAF.replace("ALLOWED", "false"), encoding="utf-8")
            c = check(binary, warm, profile)
            fresh = check(binary, cold, profile)
            assert c == fresh and c[0] == 19 and b"changed" in c[1], (profile, c, fresh)


if __name__ == "__main__":
    main(sys.argv[1])
