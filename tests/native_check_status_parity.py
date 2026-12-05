"""Reference oracle against the actual stock native WOSY Check binary.

This does not model the analyzer or translate its output into a proof. It
exercises public publication (exit code, bytes and a real authored file) using
two real authored requirements on one unchanged input.
"""
from pathlib import Path
import hashlib
import subprocess
import sys
import tempfile


MANIFEST = """
[package]
name = "app"
default_target = "app"
[comments]
categories = []
[builders.never]
command = ["fixture-must-not-build"]
toolchain_identity = "consumer parity"
[runners.never]
command = ["fixture-must-not-run"]
[targets.app]
root = "main.w"
[targets.app.artifacts.main]
artifact = "RuntimeStdio"
[targets.app.artifacts.main.profiles.dev]
backend = "llvm"
output = "native"
builder = "never"
run_runner = "never"
[targets.app.profiles.dev]
main_artifact = "main"
"""
SOURCE = """%%start
core.require(false, { .stdout = "first"; .stderr = ""; .code = 17; .files = []; });
core.require(false, { .stdout = "second"; .stderr = ""; .code = 340282366920938463463374607431768211456;
    .files = [{ .path = "check-status.txt"; .text = "ação"; }]; });
%%end
"""


def main():
    executable = Path(sys.argv[1]).resolve(strict=True)
    expected_sha256 = sys.argv[2]
    with executable.open("rb") as handle:
        actual_sha256 = hashlib.file_digest(handle, "sha256").hexdigest()
    if actual_sha256 != expected_sha256:
        raise SystemExit("refusing a Check binary without the expected revision hash")
    with tempfile.TemporaryDirectory(prefix="wosy-native-check-status-") as directory:
        root = Path(directory)
        (root / "wosy.toml").write_text(MANIFEST, encoding="utf-8")
        source = root / "main.w"
        source.write_text(SOURCE, encoding="utf-8")
        produced = root / ".wosy" / "outputs" / "check" / "check-status.txt"
        result = subprocess.run(
            [executable, "check", "app", "--main-flow-only", "--all-errors"],
            cwd=root, capture_output=True, timeout=15,
        )
        assert (result.returncode, result.stdout, result.stderr) == (17, b"firstsecond", b""), result
        assert produced.read_bytes() == "ação".encode()
        assert not (root / ".wosy/artifacts").exists()
        produced.unlink()
        source.write_text(SOURCE.replace(".code = 17", ".code = 0"), encoding="utf-8")
        refused = subprocess.run(
            [executable, "check", "app", "--main-flow-only", "--all-errors"],
            cwd=root, capture_output=True, timeout=15,
        )
        assert refused.returncode != 0 and refused.stdout == b"" and not produced.exists(), refused
        print(f"Native Check publication parity passed against {actual_sha256}")


if __name__ == "__main__":
    main()
