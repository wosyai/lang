"""Qualify Parse, Check, Build, and Run through one installed WOSY CLI."""
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile


def exercise(compiler, root, *, rejected_check=False):
    environment = {**os.environ, "WOSY_INCREMENTAL": "1"}
    slot = environment.get("WOSY_BUILD_SLOT")

    def invoke(command, *options, status=0):
        argv = [compiler, command, "app"]
        if command != "parse":
            argv.extend(("--profile", "dev"))
        argv.extend(options)
        if command == "build" and slot:
            argv.insert(0, slot)
        result = subprocess.run(argv, cwd=root, env=environment,
                                capture_output=True, timeout=240, check=False)
        assert result.returncode == status, (argv, result.returncode, result.stdout, result.stderr)
        return result

    def selection():
        data = manifest.read_bytes()
        executable = Path(json.loads(data)["executable"])
        binary = executable.read_bytes()
        assert binary.startswith(b"\x7fELF"), executable
        return data, binary

    if rejected_check:
        entry = root / "src/main.w"
        entry.write_text("""%%start
i32 initial = 7;
core.require(initial == 7, { .stdout = "author's current failure"; .stderr = ""; .code = 23; .files = []; });
%%end
""", encoding="utf-8")

    first = invoke("build")
    assert b"incremental compiler LLVM compared" in first.stderr, first.stderr
    manifest = root / ".wosy/artifacts/app/dev/main/incremental/artifact-manifest.json"
    selected = selection()
    initial_run = invoke("run")
    assert selection() == selected

    for _ in range(2):
        checked = invoke("check", "--main-flow-only", "--all-errors")
        assert checked.stdout == checked.stderr == b"", checked
        assert (root / ".wosy/incremental-daemon").is_dir()
        assert selection() == selected, "Check modified the selected Build generation"

    parsed = invoke("parse")
    assert b"incremental Parse reused acknowledged authored CST" in parsed.stderr, parsed.stderr
    assert json.loads((root / ".wosy/cst/current.json").read_bytes())
    assert selection() == selected, "Parse modified the selected Build generation"

    if rejected_check:
        original = entry.read_bytes()
        edited = original.replace(b"i32 initial = 7;", b"i32 initial = 4;")
        assert edited != original
        entry.write_bytes(edited)

        def expect_failed_check():
            failed = invoke("check", "--main-flow-only", "--all-errors", status=23)
            assert failed.stdout.strip() == b"author's current failure" and not failed.stderr, failed

        expect_failed_check()
        assert selection() == selected, "Failed Check replaced the selected Build"
        stale = invoke("run", status=1)
        assert b"artifact manifest is stale" in stale.stderr, stale.stderr
        assert selection() == selected, "Stale Run changed the selected Build"

        entry.write_bytes(original)
        restored = invoke("run")
        assert (restored.stdout, restored.stderr) == (initial_run.stdout, initial_run.stderr)
        assert selection() == selected, "Exact source restoration unnecessarily changed Build"

        # Check owns this diagnostic. Explicit Build and Run are independent.
        entry.write_bytes(edited)
        expect_failed_check()
        invoke("build")
        rebuilt = selection()
        assert rebuilt[0] != selected[0], "Explicit Build did not select the edited source"
        invoke("run")
        expect_failed_check()
        assert selection() == rebuilt, "Rejected Check changed the edited Build"
        return

    warm = invoke("build")
    assert b"incremental build reused compiler LLVM" in warm.stderr, warm.stderr
    assert selection()[1] == selected[1], "Equal inputs produced a different executable"
    repeat_run = invoke("run")
    assert (repeat_run.stdout, repeat_run.stderr) == (initial_run.stdout, initial_run.stderr)


if __name__ == "__main__":
    compiler = Path(sys.argv[1]).resolve(strict=True)
    fixture = Path(__file__).parent / "fixtures/build/short_circuit_project/project"
    with tempfile.TemporaryDirectory(prefix="wosy-ordinary-lifecycle-") as directory:
        project = Path(directory) / "project"
        shutil.copytree(fixture, project)
        exercise(compiler, project)
        rejected = Path(directory) / "rejected"
        shutil.copytree(fixture, rejected)
        exercise(compiler, rejected, rejected_check=True)
    print("PASS one installed CLI: Parse, retained LLVM, and Build/Run independent of rejected Check")
