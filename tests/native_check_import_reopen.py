"""Public Check parity for an import edit across fresh OS processes.

The reference and candidate must emit exactly the authored result on both
targets, including after the import alone changes. This checks observables;
a pass is NOT evidence that the candidate consumed an evaluator checkpoint.
"""
import argparse
import hashlib
from pathlib import Path
import subprocess
import tempfile

from native_check_status_parity import MANIFEST


ROOT = '''%%start
lib = namespace app "leaf.w";
i8 chosen = lib.choose(7);
%%end
'''
LEAF = '''%%start
i8(i8) choose = fn(entry) {
    core.require(entry == ADMITTED, { .stdout = "TOKEN"; .stderr = ""; .code = 19;
        .files = [{ .path = "receipt.txt"; .text = "TOKEN"; }]; });
    entry
};
%%end
'''


def fixture(root, token):
    root.mkdir()
    (root / "wosy.toml").write_text(MANIFEST + """
[targets.app.artifacts.main.profiles.wasm]
backend = "llvm"
output = "wasm-wasip1"
builder = "never"
run_runner = "never"
[targets.app.profiles.wasm]
main_artifact = "main"
""")
    (root / "main.w").write_text(ROOT)
    write_import(root, token)


def write_import(root, token):
    admitted = "7" if token == "before" else "8"
    (root / "leaf.w").write_text(LEAF.replace("TOKEN", token).replace("ADMITTED", admitted))


def observe(cli, root, profile, token):
    artifact = root / ".wosy/outputs/check/receipt.txt"
    artifact.unlink(missing_ok=True)
    result = subprocess.run([cli, "check", "app", "--profile", profile,
                             "--main-flow-only", "--all-errors"], cwd=root,
                            capture_output=True, timeout=30)
    observed = (result.returncode, result.stdout, result.stderr,
                artifact.read_bytes() if artifact.is_file() else None)
    expected = (0, b"", b"", None) if token == "before" else (19, token.encode(), b"", token.encode())
    if observed != expected:
        raise AssertionError(f"{profile}: expected {expected!r}; received {observed!r}")
    return observed


def run(reference, candidate):
    for profile in ("dev", "wasm"):
        with tempfile.TemporaryDirectory(prefix="wosy-check-import-") as directory:
            parent = Path(directory)
            root = parent / "candidate"
            fixture(root, "before")
            main_hash = hashlib.sha256((root / "main.w").read_bytes()).digest()
            for step, token in enumerate(("before", "before", "after")):
                if step == 2:
                    write_import(root, token)
                cold = parent / str(step)
                fixture(cold, token)
                if observe(reference, cold, profile, token) != observe(candidate, root, profile, token):
                    raise AssertionError("warm and cold Check diverged")
                if hashlib.sha256((root / "main.w").read_bytes()).digest() != main_hash:
                    raise AssertionError("main changed")
            print(f"{profile}: exact Check status, streams and recreated authored file matched cold at all three steps")


def pinned_binary(path, expected_hash):
    binary = Path(path).resolve(strict=True)
    with binary.open("rb") as handle:
        actual_hash = hashlib.file_digest(handle, "sha256").hexdigest()
    if actual_hash != expected_hash:
        raise SystemExit(f"refusing {binary.name}: binary hash does not match the pinned revision")
    return binary


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("reference")
    parser.add_argument("reference_sha256")
    modes = parser.add_mutually_exclusive_group(required=True)
    modes.add_argument("--candidate", nargs=2, metavar=("PATH", "SHA256"))
    modes.add_argument("--reference-only", action="store_true",
                       help="Validate the fixture against the cold oracle, not any reuse implementation")
    options = parser.parse_args()
    reference = pinned_binary(options.reference, options.reference_sha256)
    if options.reference_only:
        print("Reference-only calibration: not evidence of reuse")
        run(reference, reference)
    else:
        path, sha = options.candidate
        candidate = pinned_binary(path, sha)
        if sha == options.reference_sha256:
            raise SystemExit("candidate and reference have identical bytes; use --reference-only")
        run(reference, candidate)
