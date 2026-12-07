"""Public staged release acceptance (custody and output; see internal reuse test)."""
import fcntl
import json
import os
import shutil
import subprocess
from itertools import product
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


def leaf_text(allowed, callable_check):
    if callable_check:
        marker = 'require(ALLOWED,'
        call = LEAF.replace(marker, 'require(entry == ' + ('7' if allowed == 'true' else '8') + ',')
        return call.replace("%%start\n", "%%start\nunit(i8) check_value = fn(entry) {\n").replace("%%end", "};\n%%end")
    return LEAF.replace("ALLOWED", allowed)


def single_text(allowed):
    return leaf_text(allowed, True).replace("%%end", "check_value(7);\n%%end")


def fixture(root, allowed, nested=False, callable_check=False, single=False, transitive=False):
    root.mkdir()
    manifest = MANIFEST
    source = root
    if nested:
        manifest = manifest.replace("[package]", '[package]\nsource_root = "src"')
        manifest = manifest.replace('root = "main.w"', 'root = "src/main.w"')
        source = root / "src"
        source.mkdir()
    (root / "wosy.toml").write_text(manifest, encoding="utf-8")
    if single:
        entry = source / "main.w"
        entry.write_text(single_text(allowed), encoding="utf-8")
        return entry
    main = MAIN.replace("%%end", "lib.check_value(7);\n%%end") if callable_check else MAIN
    if transitive:
        # Only the leaf contains the changing contract. Neither caller changes.
        middle = MAIN.replace("%%end", "unit(i8) forward = fn(x) { lib.check_value(x); };\n%%end")
        (source / "middle.w").write_text(middle, encoding="utf-8")
        main = MAIN.replace("library.w", "middle.w").replace("%%end", "lib.forward(7);\n%%end")
    (source / "main.w").write_text(main, encoding="utf-8")
    leaf = source / "library.w"
    leaf.write_text(leaf_text(allowed, callable_check), encoding="utf-8")
    return leaf


def check(binary, project, profile):
    result = subprocess.run(
        [binary, "check", "app", "--profile", profile, "--main-flow-only", "--all-errors"],
        cwd=project, capture_output=True, timeout=30,
    )
    return result.returncode, result.stdout, result.stderr


def main(path, incumbent_path):
    binary = Path(path).absolute()
    incumbent = Path(incumbent_path).absolute()
    for profile, nested, mode in product(("dev", "wasm"), (False, True), ("plain", "callable", "single", "transitive")):
        callable_check = mode in ("callable", "transitive")
        single = mode == "single"
        with tempfile.TemporaryDirectory(prefix="wosy-installed-check-") as work:
            warm, cold = [Path(work) / n for n in ("warm", "independent")]
            leaf = fixture(warm, "true", nested, callable_check, single, mode == "transitive")
            fixture(cold, "false", nested, callable_check, single, mode == "transitive")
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
            leaf.write_text(single_text("false") if single else leaf_text("false", callable_check), encoding="utf-8")
            c = check(binary, warm, profile)
            fresh = check(binary, cold, profile)
            before = check(incumbent, cold, profile)
            assert c == fresh == before and c == (19, b"changed", b""), (profile, mode, nested, c, fresh, before)
            # Reopening a *failing* startup must still publish exactly once.
            # A retained decision is not a second publisher or authority to suppress output.
            assert check(binary, warm, profile) == c


def proof_parity(binary, incumbent):
    binary, incumbent = Path(binary).absolute(), Path(incumbent).absolute()
    initial = """%%start
i16(i16) same = fn(v) { v };
i16 result = same(7);
proof unchanged for same(entry) -> (out) ensures (out == core.old(entry)) {}
%%end
"""
    for profile in ("dev", "wasm"):
        with tempfile.TemporaryDirectory(prefix="wosy-installed-proof-") as work:
            warm, cold = Path(work) / "warm", Path(work) / "cold"
            source = fixture(warm, "true", single=True)
            source.write_text(initial, encoding="utf-8")
            expected = (0, b"", b"")
            assert check(incumbent, warm, profile) == expected
            for _ in range(2):
                result = check(binary, warm, profile)
                assert result == expected, (profile, "valid proof", result)
            opposite = initial.replace("out ==", "out !=")
            source.write_text(opposite, encoding="utf-8")
            fixture(cold, "true", single=True).write_text(opposite, encoding="utf-8")
            oracle = check(incumbent, cold, profile)
            assert oracle[0] == 1 and b"proof obligation failed" in oracle[2], oracle
            for project in (warm, cold):
                result = check(binary, project, profile)
                assert result == oracle, (profile, "refuted proof", result, oracle)



def proof_reuse(binary, incumbent):
    """Observe the canonical evaluator's receipt after durable owner commit."""
    source = """%%start
i16(i16) same = fn(v) { v };
i16 result = same(7);
proof unchanged for same(entry) -> (out) ensures (out == core.old(entry)) {}
%%end
"""
    for profile, transitive in product(("dev", "wasm"), (False, True)):
        with tempfile.TemporaryDirectory(prefix="wosy-installed-reuse-") as tmp:
            tmp = Path(tmp)
            warm, cold = tmp / "warm", tmp / "cold"
            leaf = fixture(warm, "true", single=not transitive, transitive=transitive)
            cold_leaf = fixture(cold, "true", single=not transitive, transitive=transitive)
            if transitive:
                # Import the producer without inventing a second startup call.
                for folder in (warm, cold):
                    (folder / "main.w").write_text(MAIN.replace("library.w", "middle.w"))
                    (folder / "middle.w").write_text(MAIN)
            leaf.write_text(source)
            cold_leaf.write_text(source)
            trace = tmp / "receipt.jsonl"

            def run(project, expected):
                command = [binary, "check", "app", "--profile", profile,
                           "--main-flow-only", "--all-errors"]
                result = subprocess.run(command, cwd=project, capture_output=True, timeout=30,
                                        env=dict(os.environ, WOSY_TEST_RECEIPT_PATH=str(trace)))
                lines = trace.read_text().splitlines()
                assert len(lines) == 1, lines
                trace.unlink()
                pid, offered, consumed, produced = json.loads(lines[0])
                assert (offered, consumed, produced) == expected, (profile, transitive, lines)
                return pid, (result.returncode, result.stdout, result.stderr)

            first_pid, first = run(warm, (False, False, True))
            second_pid, second = run(warm, (True, True, False))
            assert first_pid != second_pid
            assert first == second == check(incumbent, cold, profile) == (0, b"", b"")
            changed = source.replace("out ==", "out !=")
            leaf.write_text(changed)
            cold_leaf.write_text(changed)
            oracle = check(incumbent, cold, profile)
            assert oracle[0] == 1 and b"proof obligation failed" in oracle[2], (profile, transitive, oracle)
            changed_pid, result = run(warm, (False, False, True))
            resumed_pid, resumed = run(warm, (True, True, False))
            _, independently_cold = run(cold, (False, False, True))
            assert changed_pid != resumed_pid
            assert result == resumed == independently_cold == oracle
            leaf.write_text(source)
            _, reverted = run(warm, (False, False, True))
            assert reverted == first
            print(f"{profile}: {'transitive leaf' if transitive else 'root'} named proof valid and refuted reused across PIDs; edit invalidated; cold diagnostics identical")


def malformed_parity(binary,incumbent):
    binary,incumbent=map(lambda s:Path(s).absolute(),(binary,incumbent))
    with tempfile.TemporaryDirectory(prefix="wosy-installed-malformed-") as work:
        root=Path(work)/"project"
        source=fixture(root,"true",single=True)
        source.write_text("%%start\nthis = ;\n%%end\n")
        oracle=check(incumbent,root,"dev")
        assert oracle[0]==2 and b"S0001" in oracle[2],oracle
        assert check(binary,root,"dev")==oracle


def standard_command_parity(binary, incumbent):
    binary, incumbent = (Path(path).absolute() for path in (binary, incumbent))
    cases = (
        ("check", "app", "--profile", "dev", "--all-errors"),
        ("check", "app", "--profile", "no_such_profile", "--main-flow-only", "--all-errors"),
        ("check", "no_such_target", "--profile", "dev", "--main-flow-only", "--all-errors"),
        ("build", "app", "--profile", "dev"),
    )
    with tempfile.TemporaryDirectory(prefix="wosy-standard-cli-", dir=binary.parents[2]) as work:
        prefix = Path(work)
        (prefix / "bin").mkdir()
        no_companion = prefix / "bin/wosy"
        os.link(binary, no_companion)
        project = prefix / "project"
        fixture(project, "true", single=True)

        def run(tool, argv):
            done = subprocess.run([tool, *argv], cwd=project, capture_output=True, timeout=30)
            return done.returncode, done.stdout, done.stderr

        for argv in cases:
            oracle = run(incumbent, argv)
            assert run(binary, argv) == oracle, (argv, oracle, run(binary, argv))
            if argv[0] == "build" or "--main-flow-only" not in argv:
                received = run(no_companion, argv)
                assert received == oracle, (argv, oracle, received)


def standard_command_lifecycle(binary, incumbent):
    """Exercise the *unmodified* installed binary on one real buildable project.

    This proves ordinary command composition and independence, not reuse of
    shared preparation nodes across Parse/Build/Run. That still requires
    exposing those nodes through the same incremental query pipeline.
    """
    binary, incumbent = (Path(path).absolute() for path in (binary, incumbent))
    source = Path(__file__).parent / "fixtures/build/short_circuit_project/project"
    with tempfile.TemporaryDirectory(prefix="wosy-standard-lifecycle-") as work:
        root = Path(work)
        for prefix, tool in (("paired", binary), ("unpaired", incumbent)):
            project = root / prefix
            shutil.copytree(source, project)
            trace = root / f"{prefix}-receipt.jsonl"

            def run(*argv):
                env = dict(os.environ, WOSY_TEST_RECEIPT_PATH=str(trace))
                done = subprocess.run([tool, *argv], cwd=project, env=env, capture_output=True, timeout=30)
                return done.returncode, done.stdout, done.stderr

            # Build and Run succeed before any Check. Warm Check can neither
            # rewrite the build receipt nor replace the published executable.
            for argv in (("parse", "app"), ("build", "app"), ("run", "app")):
                r = run(*argv)
                assert r[0] == 0, (prefix, argv, r)
            manifest = project / ".wosy/artifacts/app/dev/main/artifact-manifest.json"
            before = manifest.read_bytes()
            executable = Path(json.loads(before)["executable"])
            output = executable.read_bytes()
            source_before = (project / "src/main.w").read_bytes()
            args = ("check", "app", "--profile", "dev", "--main-flow-only", "--all-errors")
            a = run(*args)
            b = run(*args)
            assert a == b == (0, b"", b""), (prefix, a, b)
            assert not trace.exists(), "a test observer leaked into a production or incumbent binary"
            assert manifest.read_bytes() == before and executable.read_bytes() == output
            assert (project / "src/main.w").read_bytes() == source_before
            assert run("run", "app")[0] == 0
            if prefix == "paired":
                assert (project / ".wosy/incremental-daemon").is_dir()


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
    main(sys.argv[1], sys.argv[2])
    reject_modified_install(sys.argv[1])
    proof_parity(sys.argv[1], sys.argv[2])
    if "--observe-reuse-bin" in sys.argv[3:]:
        observed = sys.argv[sys.argv.index("--observe-reuse-bin") + 1]
        proof_reuse(observed, sys.argv[2])
        standard_command_lifecycle(sys.argv[1], sys.argv[2])
    elif "--observe-reuse" in sys.argv[3:]:
        proof_reuse(sys.argv[1], sys.argv[2])
    malformed_parity(sys.argv[1], sys.argv[2])
    standard_command_parity(sys.argv[1], sys.argv[2])
