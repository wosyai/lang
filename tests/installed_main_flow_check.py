"""Public staged release acceptance (custody and output; see internal reuse test)."""
import fcntl
import os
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


def fixture(root, allowed, nested=False):
    root.mkdir()
    manifest = MANIFEST
    source = root
    if nested:
        manifest = manifest.replace("[package]", '[package]\nsource_root = "src"')
        manifest = manifest.replace('root = "main.w"', 'root = "src/main.w"')
        source = root / "src"
        source.mkdir()
    (root / "wosy.toml").write_text(manifest, encoding="utf-8")
    (source / "main.w").write_text(MAIN, encoding="utf-8")
    leaf = source / "library.w"
    leaf.write_text(LEAF.replace("ALLOWED", allowed), encoding="utf-8")
    return leaf


def check(binary, project, profile):
    result = subprocess.run(
        [binary, "check", "app", "--profile", profile, "--main-flow-only", "--all-errors"],
        cwd=project, capture_output=True, timeout=30,
    )
    return result.returncode, result.stdout, result.stderr


def main(path):
    binary = Path(path).absolute()
    for profile, nested in [(p, n) for p in ("dev", "wasm") for n in (False, True)]:
        with tempfile.TemporaryDirectory(prefix="wosy-installed-check-") as work:
            warm, cold = [Path(work) / n for n in ("warm", "independent")]
            leaf = fixture(warm, "true", nested)
            fixture(cold, "false", nested)
            a = check(binary, warm, profile)
            assert a[0] == 0, (profile, a)
            store = warm / ".wosy" / "incremental-daemon"
            assert store.is_dir(), f"{profile}: installed Check did not open the local custody store"
            owner = os.open(store.parent, os.O_RDONLY | os.O_DIRECTORY)
            try:
                fcntl.flock(owner, fcntl.LOCK_EX | fcntl.LOCK_NB)
                busy = check(binary, warm, profile)
                assert busy[0] != 0 and not busy[1] and b"already reserved" in busy[2], (profile, busy)
            finally:
                os.close(owner)
            b = check(binary, warm, profile)
            assert a == b, (profile, a, b)
            leaf.write_text(LEAF.replace("ALLOWED", "false"), encoding="utf-8")
            c = check(binary, warm, profile)
            fresh = check(binary, cold, profile)
            assert c == fresh and c[0] == 19 and b"changed" in c[1], (profile, c, fresh)


def reject_modified_install(path):
    binary = Path(path).absolute()
    # Use a private disposable staging prefix on the same filesystem.
    with tempfile.TemporaryDirectory(prefix="wosy-package-negative-", dir=binary.parent.parent.parent) as work:
        prefix = Path(work)
        (prefix / "bin").mkdir()
        (prefix / "libexec").mkdir()
        staged = prefix / "bin/wosy"
        os.link(binary, staged)
        project = prefix / "project"
        fixture(project, "false")
        missing = check(staged, project, "dev")
        assert missing[0] == 2 and not missing[1] and b"cannot open the packaged companion" in missing[2], missing
        companion = prefix / "libexec/wosy-main-flow-owner"
        companion.symlink_to(binary.parent.parent / "libexec/wosy-main-flow-owner")
        link = check(staged, project, "dev")
        assert link[0] == 2 and not link[1] and b"cannot open the packaged companion" in link[2], link
        companion.unlink()
        os.mkfifo(companion)
        fifo = check(staged, project, "dev")
        assert fifo[0] == 2 and not fifo[1] and b"packaged companion is not a regular file" in fifo[2], fifo
        companion.unlink()
        companion.write_bytes(b"not the packaged Check owner")
        corrupt = check(staged, project, "dev")
        assert corrupt[0] == 2 and not corrupt[1] and b"packaged companion digest does not match" in corrupt[2], corrupt
        assert not (project / ".wosy").exists(), "failed package admission created project state"


if __name__ == "__main__":
    main(sys.argv[1])
    reject_modified_install(sys.argv[1])
