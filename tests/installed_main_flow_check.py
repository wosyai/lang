"""Public staged release acceptance (custody and output; see internal reuse test)."""
import fcntl
import json
import os
import shutil
import subprocess
from itertools import product
import sys
import tempfile
import time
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



def proof_reuse(binary, incumbent, *, boolean=False, floating=False):
    """Witness actual Dev3 evaluation/restoration in independent processes."""
    main = """%%start
a = namespace app "a.w";
b = namespace app "b.w";
c = namespace app "c.w";
i32 d = a.value + 9;
core.require(d == 21 && b.value == 6 && c.value == 13, {
    .stdout = "changed"; .stderr = ""; .code = 19; .files = [];
});
%%end
"""
    old_a = "%%start\ni32 value = 5 + 7;\n%%end\n"
    new_a = old_a.replace("5 + 7", "155 + 7")
    source_b = "%%start\ni32 value = 2 + 4;\n%%end\n"
    source_c = "%%start\ni32 value = 6 + 7;\n%%end\n"
    if boolean:
        # Same dependency graph, but A, B and D now produce Boolean results.
        main = main.replace("i32 d = a.value + 9;", "bool d = !a.value;")
        main = main.replace("d == 21 && b.value == 6", "d && b.value")
        old_a = "%%start\nbool value = 5 > 7;\n%%end\n"
        new_a = old_a.replace("5 > 7", "155 > 7")
        source_b = "%%start\nbool value = 2 < 4;\n%%end\n"
    if floating:
        assert boolean
        old_a = "%%start\nf64 threshold_input = 5.0;\nbool value = threshold_input > 7.0;\n%%end\n"
        new_a = old_a.replace("5.0", "155.0")
        source_b = "%%start\nf32 sample = 2.0;\nbool value = sample < 4.0;\n%%end\n"
    for profile in ("dev", "wasm"):
        with tempfile.TemporaryDirectory(prefix="wosy-installed-query-") as tmp:
            tmp = Path(tmp)
            warm, cold = tmp / "warm", tmp / "cold"
            for project, a in ((warm, old_a), (cold, new_a)):
                fixture(project, "true", single=True).write_text(main)
                for name, source in (("a", a), ("b", source_b), ("c", source_c)):
                    (project / f"{name}.w").write_text(source)
            trace = tmp / "receipt.jsonl"

            def run(project):
                command = [binary, "check", "app", "--profile", profile,
                           "--main-flow-only", "--all-errors"]
                result = subprocess.run(command, cwd=project, capture_output=True, timeout=30,
                                        env=dict(os.environ, WOSY_TEST_RECEIPT_PATH=str(trace)))
                reply = (result.returncode, result.stdout, result.stderr)
                assert trace.exists(), (profile, reply, "no typed query work was observed")
                events = [json.loads(row) for row in trace.read_text().splitlines()]
                trace.unlink()
                assert len(events) == 4, (profile, reply, events)
                assert len(set(row[0] for row in events)) == 1
                pid = events[0][0]
                return pid, [(op, bytes(key).hex(), [bytes(dep).hex() for dep in deps])
                             for _, op, key, deps in events], reply

            first_pid, first, initial = run(warm)
            assert initial == check(incumbent, warm, profile) == (0, b"", b""), (profile, initial, first)
            assert [op for op, _, _ in first] == ["evaluated"] * 4, first
            dependencies = [deps for _, _, deps in first]
            assert dependencies == [[], [], [], [first[0][1]]], first

            warm_pid, restarts, same = run(warm)
            assert same == initial and warm_pid != first_pid
            assert restarts == [("restored", key, deps) for _, key, deps in first], restarts

            manifest = warm / "wosy.toml"
            before_manifest = manifest.read_text()
            updated_manifest = before_manifest.replace("fixture-must-not-run", "changed-unused-runner")
            assert updated_manifest != before_manifest
            manifest.write_text(updated_manifest)
            _, unrelated, same = run(warm)
            assert same == initial and unrelated == restarts, (profile, unrelated)

            # Parser policy really is part of the scoped evaluator identity,
            # unlike an unrelated runner declaration in the same manifest.
            manifest.write_text(updated_manifest.replace('["WHY"]', '["WHY", "TYPE"]'))
            _, changed_policy, same = run(warm)
            assert same == initial and changed_policy == first, (profile, changed_policy)
            manifest.write_text(before_manifest)
            _, reverted_policy, same = run(warm)
            assert same == initial and reverted_policy == restarts, (profile, reverted_policy)

            (warm / "a.w").write_text(new_a)
            changed_pid, changed, updated = run(warm)
            assert changed_pid != warm_pid
            assert updated == check(incumbent, cold, profile) == (19, b"changed", b""), (profile, updated, changed)
            assert [op for op, _, _ in changed] == ["evaluated", "restored", "restored", "evaluated"], changed
            assert changed[1:3] == restarts[1:3], changed
            assert changed[0][1] != first[0][1] and changed[3][1] != first[3][1]
            assert changed[3][2] == [changed[0][1]], changed

            _, without_cache, independently_cold = run(cold)
            assert [op for op, _, _ in without_cache] == ["evaluated"] * 4, without_cache
            assert updated == independently_cold

            # Loss of this disposable recomputable cache must never retain
            # a prior directive or require dropping any authored source.
            shutil.rmtree(warm / ".wosy" / "incremental-daemon")
            lost_pid, recovered, outcome = run(warm)
            assert lost_pid != changed_pid and outcome == updated
            assert recovered == [("evaluated", key, deps) for _, key, deps in changed], recovered
            reopened_pid, recovered_warm, same_outcome = run(warm)
            assert reopened_pid != lost_pid and same_outcome == outcome
            assert recovered_warm == [("restored", key, deps) for _, key, deps in changed], recovered_warm
            print(f"{profile}/{'mixed Boolean/integer' if boolean else 'integer'}: A/D re-evaluated, B/C restored; cold parity and cache-loss reopen verified")


def reached_boolean_atoms(binary, incumbent):
    source = """%%start
bool value = (4 < 1) && (2 < 1);
core.require(!value, { .stdout = "active"; .stderr = ""; .code = 23; .files = []; });
%%end
"""
    for profile in ("dev", "wasm"):
        with tempfile.TemporaryDirectory(prefix="wosy-reached-atom-") as directory:
            base = Path(directory)
            project = base / "project"
            entry = fixture(project, "true", single=True)
            trace = base / "receipt.jsonl"

            def check_with_receipts(text, expected):
                entry.write_text(text, encoding="utf-8")
                command = [binary, "check", "app", "--profile", profile,
                           "--main-flow-only", "--all-errors"]
                result = subprocess.run(command, cwd=project, capture_output=True,
                                        timeout=30, env=dict(os.environ, WOSY_TEST_RECEIPT_PATH=str(trace)))
                assert (result.returncode, result.stdout, result.stderr) == expected, result
                assert check(incumbent, project, profile) == expected
                events = [json.loads(row) for row in trace.read_text().splitlines()]
                trace.unlink()
                return [(op, key) for _, op, key, _ in events]

            initial = check_with_receipts(source, (0, b"", b""))
            assert [op for op, _ in initial] == ["evaluated"], initial
            skipped_source = source.replace("(2 < 1)", "(2 < 5)")
            skipped = check_with_receipts(skipped_source, (0, b"", b""))
            assert skipped == [("restored", initial[0][1])], skipped
            activated_source = skipped_source.replace("(4 < 1)", "(4 < 7)")
            activated = check_with_receipts(activated_source, (23, b"active", b""))
            assert [op for op, _ in activated] == ["evaluated", "evaluated"], activated
            assert activated[0][1] != initial[0][1] and activated[0][1] != activated[1][1]
            warm = check_with_receipts(activated_source, (23, b"active", b""))
            assert warm == [("restored", key) for _, key in activated], warm
            print(f"{profile}: canonical short-circuit visits only reached atoms; cold parity verified")


def malformed_parity(binary,incumbent):
    binary,incumbent=map(lambda s:Path(s).absolute(),(binary,incumbent))
    with tempfile.TemporaryDirectory(prefix="wosy-installed-malformed-") as work:
        root=Path(work)/"project"
        source=fixture(root,"true",single=True)
        source.write_text("%%start\nthis = ;\n%%end\n")
        oracle=check(incumbent,root,"dev")
        assert oracle[0]==2 and b"S0001" in oracle[2],oracle
        assert check(binary,root,"dev")==oracle


def ordinary_command(tool, arguments):
    command = [tool, *arguments]
    slot = os.environ.get("WOSY_BUILD_SLOT")
    if slot and arguments[0] == "build":
        # The Build budget starts after the queue admits it. A link in
        # another front must not spend this project's compiler timeout.
        return [slot, "timeout", "--kill-after=5s", "90s", *command]
    return command


def run_ordinary(tool, arguments, *, cwd, env=None):
    """Wait for shared capacity without restaging verified package images.

    An ordinary Build is never run outside the coordinator, and a refusal is
    never counted as matching CLI behavior. Only the coordinator's precise
    pre-execution disk-floor message is retryable; the command's own outcome,
    including a real failure, always reaches the existing parity assertions.
    """
    command = ordinary_command(tool, arguments)
    if len(command) == len(arguments) + 1:
        return subprocess.run(command, cwd=cwd, env=env, capture_output=True, timeout=240)
    capacity = b"Shared build needs 1600 MiB free; found "
    cutoff = time.monotonic() + 180
    warned = False
    while True:
        result = subprocess.run(command, cwd=cwd, env=env, capture_output=True, timeout=900)
        if result.returncode != 73 or result.stdout or not result.stderr.startswith(capacity):
            return result
        suffix = result.stderr[len(capacity):]
        free, separator, unit = suffix.partition(b" ")
        if not separator or not free.isdigit() or unit != b"MiB.\n":
            return result
        if not warned:
            print(f"waiting for ordinary Build capacity: {tool} (first refusal: {free.decode()} MiB)", flush=True)
            warned = True
        if time.monotonic() >= cutoff:
            raise AssertionError(("shared capacity stayed below the Build floor", arguments, result.stderr))
        time.sleep(5)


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
            done = run_ordinary(tool, argv, cwd=project)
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
                done = run_ordinary(tool, argv, cwd=project, env=env)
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
            entry = project / "src/main.w"
            source_before = entry.read_bytes()
            args = ("check", "app", "--profile", "dev", "--main-flow-only", "--all-errors")
            a = run(*args)
            b = run(*args)
            assert a == b == (0, b"", b""), (prefix, a, b)
            assert not trace.exists(), "a test observer leaked into a production or incumbent binary"
            assert manifest.read_bytes() == before and executable.read_bytes() == output
            assert entry.read_bytes() == source_before
            assert run("run", "app")[0] == 0

            # A failing authoritative Check may observe a newer source
            # revision, but never advances or overwrites the Build selection.
            # Use a literal contract so this is a lifecycle test, not a
            # second test of effectful startup analysis.
            failure_source = leaf_text("false", False).encode("utf-8")
            entry.write_bytes(failure_source)
            try:
                failed = run(*args)
                assert failed == (19, b"changed", b""), (prefix, failed)
                assert manifest.read_bytes() == before and executable.read_bytes() == output
                assert entry.read_bytes() == failure_source
            finally:
                entry.write_bytes(source_before)
            assert run("run", "app")[0] == 0
            assert manifest.read_bytes() == before and executable.read_bytes() == output
            assert not trace.exists(), "a test observer leaked during rejected Check"
            if prefix == "paired":
                assert (project / ".wosy/incremental-daemon").is_dir()
            print(f"{prefix}: Parse, Build and Run before Check; passing and failing Checks preserved executable; Run after Check", flush=True)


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


def equivalent_primitive_inputs(binary, incumbent):
    """Observed producer computation may change without a consumer input change."""
    binary, incumbent = (Path(path).absolute() for path in (binary, incumbent))
    program = '%%start\na = namespace app "a.w";\nb = namespace app "b.w";\ni32 result = a.value + 9;\ncore.require(result == 13 && b.value == 6, {\n    .stdout = "changed"; .stderr = ""; .code = 19; .files = [];\n});\n%%end\n'
    def source(typ, n): return '%%start\n'+typ+' value = '+n+';\n%%end\n'

    boolean_program = program.replace('i32 result = a.value + 9;', 'bool result = !a.value;').replace(
        'result == 13 && b.value == 6', 'result && b.value'
    )
    cases = (
        ("i32", program, "2 + 4", "2 + 2", "3 + 1", "3 + 2"),
        ("bool", boolean_program, "2 < 4", "5 > 7", "1 > 2", "5 > 3"),
    )

    for typ, entry, other, initial_lexeme, equal_lexeme, changed_lexeme in cases:
        for profile in ("dev", "wasm"):
            with tempfile.TemporaryDirectory(prefix="dev6-equal-typed-value-") as raw:
                root = Path(raw)
                warm, cold, trace = root/"warm", root/"cold", root/"events"
                for project in (warm,cold):
                    fixture(project,"true",single=True).write_text(entry)
                    (project/"b.w").write_text(source(typ, other))
                pids = set()
                def invoke(value, expected, status):
                    for project in (warm,cold):
                        (project/"a.w").write_text(source(typ, value))
                    r = subprocess.run([binary, "check", "app", "--profile",profile,"--main-flow-only","--all-errors"],
                                       cwd=warm, capture_output=True, timeout=30, env=dict(os.environ,WOSY_TEST_RECEIPT_PATH=str(trace)))
                    assert trace.is_file(), (profile, typ, value, r.returncode, r.stderr)
                    rows = [json.loads(row) for row in trace.read_text().splitlines()]
                    assert len({row[0] for row in rows}) == 1
                    pids.add(rows[0][0])
                    actual = [(row[1], row[2], row[3]) for row in rows]
                    trace.unlink()
                    outcome=(r.returncode,r.stdout,r.stderr)
                    assert outcome == check(incumbent,cold,profile) == status, (profile,typ,value,outcome,actual)
                    assert [row[0] for row in actual] == expected,(profile,typ,value,expected,actual)
                    return actual
                valid, invalid = (0, b"", b""), (19, b"changed", b"")
                initial=invoke(initial_lexeme, ["evaluated"]*3, valid)
                if typ == "i32":
                    equal=invoke(equal_lexeme, ["evaluated","restored","restored"], valid)
                    assert equal[0][1] != initial[0][1], "integer producer proof identity did not change"
                else:
                    # The canonical provider folds both integer comparisons
                    # to the same exact Boolean atom before memoization.
                    equal=invoke(equal_lexeme, ["restored"]*3, valid)
                    assert equal[0][1] == initial[0][1]
                assert equal[2][1] == initial[2][1]
                unequal=invoke(changed_lexeme, ["evaluated","restored","evaluated"], invalid)
                assert unequal[2][1] != equal[2][1]
                assert len(pids) == 3, pids
                print(profile, typ, "same typed value reused consumer; changed value recalculated with cold parity", flush=True)


def contextual_boolean_parity(binary, incumbent):
    """Use the original evaluator for changed scoped context on both layouts."""
    binary, incumbent = (Path(path).absolute() for path in (binary, incumbent))
    program = """%%start
unit() startup = fn {
    bool initial = [INPUT];
    bool core.context.ready = initial;
    if (core.context.ready) {
        bool core.context.ready = core.context.ready;
        core.context.ready = false;
        core.require(core.context.ready, {
            .stdout = ""; .stderr = "INNER-FALSE"; .code = 220;
            .files = [{ .path = "inner.json"; .state = core.context.ready; }];
        });
    };
    core.require(!core.context.ready, {
        .stdout = ""; .stderr = "OUTER-TRUE"; .code = 221;
        .files = [{ .path = "outer.json"; .state = core.context.ready; }];
    });
};
startup();
%%end
"""
    inner = b'{"type":{"kind":"bool"},"value":false}\n'
    outer = b'{"type":{"kind":"bool"},"value":true}\n'

    def invoke(cli, project, profile, flags):
        result = subprocess.run([cli, "check", "app", "--profile", profile, *flags],
                                cwd=project, capture_output=True, timeout=30)
        files = {p.name: p.read_bytes()
                 for p in (project / ".wosy/outputs/check").glob("*.json")}
        return result.returncode, result.stdout, result.stderr, files

    for profile, all_errors in product(("dev", "wasm"), (False, True)):
        flags = ["--main-flow-only"] + (["--all-errors"] if all_errors else [])
        expected = (220, b"", b"INNER-FALSE", {"inner.json": inner})
        if all_errors:
            expected = (220, b"", b"INNER-FALSEOUTER-TRUE", {"inner.json": inner, "outer.json": outer})
        with tempfile.TemporaryDirectory(prefix="wosy-contextual-check-") as raw:
            root = Path(raw)
            warm, cold, reference = (root / name for name in ("warm", "cold", "incumbent"))
            entry = fixture(warm, "true", single=True)
            entry.write_text(program.replace("[INPUT]", "false"))
            initial = invoke(binary, warm, profile, flags)
            assert initial == (0, b"", b"", {}), (profile, flags, initial)
            assert (warm / ".wosy/incremental-daemon").is_dir()
            for project in (cold, reference):
                fixture(project, "true", single=True).write_text(program.replace("[INPUT]", "true"))
            entry.write_text(program.replace("[INPUT]", "true"))
            actual = invoke(binary, warm, profile, flags)
            assert actual == invoke(binary, cold, profile, flags) == invoke(incumbent, reference, profile, flags) == expected, (
                profile, flags, actual, expected)
            # Authored files have create-new semantics. An occupied output
            # is a publication failure in both fresh and retained Check,
            # even when the requested bytes happen to match.
            refused = invoke(binary, warm, profile, flags)
            assert refused == invoke(incumbent, reference, profile, flags), (profile, flags, refused)
            assert refused[0] == 2 and b"already exists" in refused[2] and refused[3] == expected[3], refused
            for name in expected[3]:
                (warm / ".wosy/outputs/check" / name).unlink()
            reopened = invoke(binary, warm, profile, flags)
            assert reopened == expected, (profile, flags, reopened)
    print("scoped Boolean first/all diagnostics and create-new output matched warm and cold on both layouts")


def bounded_query_reuse(binary, incumbent):
    """Fresh public Check processes must stop before caching unreachable producers."""
    program = """%%start
i32 before = 5 + 7;
core.require(before == 11, { .stdout = "FIRST"; .stderr = ""; .code = 11; .files = []; });
i32 after = 1021 + 23;
core.require(after == 10, { .stdout = "LATER"; .stderr = ""; .code = 12; .files = []; });
%%end
"""
    for profile, scope in product(("dev", "wasm"), ([], ["--main-flow-only"])):
        with tempfile.TemporaryDirectory(prefix="wosy-bounded-query-") as directory:
            base = Path(directory)
            project, independent = base / "main", base / "reference"
            warm = fixture(project, "true", nested=True, single=True)
            reference = fixture(independent, "true", nested=True, single=True)
            trace = base / "trace.jsonl"

            def invoke(text, extra=()):
                warm.write_text(text)
                reference.write_text(text)
                flags = ["check", "app", "--profile", profile, *scope, *extra]
                actual = subprocess.run([binary, *flags], cwd=project, capture_output=True, timeout=30,
                                        env=dict(os.environ, WOSY_TEST_RECEIPT_PATH=str(trace)))
                expected = subprocess.run([incumbent, *flags], cwd=independent, capture_output=True, timeout=30)
                outcome = (actual.returncode, actual.stdout, actual.stderr)
                assert outcome == (expected.returncode, expected.stdout, expected.stderr), (profile, flags, actual, expected)
                assert trace.exists(), (profile, flags, outcome, "no provider receipt")
                events = [json.loads(row) for row in trace.read_text().splitlines()]
                trace.unlink()
                assert len({row[0] for row in events}) == 1
                return events[0][0], [row[1:] for row in events], outcome

            a_pid, cold, first = invoke(program)
            assert [row[0] for row in cold] == ["evaluated"]
            assert first == (11, b"FIRST", b"")
            edited_late = program.replace("1021 + 23", "1022 + 23")
            b_pid, stayed_bounded, same = invoke(edited_late)
            assert same == first and stayed_bounded == [["restored", *cold[0][1:]]], stayed_bounded
            c_pid, reached, both = invoke(edited_late, ["--max-errors", "2"])
            assert both == (11, b"FIRSTLATER", b"")
            assert [row[0] for row in reached] == ["restored", "evaluated"], reached
            changed = edited_late.replace("5 + 7", "5 + 6")
            d_pid, moved, later = invoke(changed)
            assert later == (12, b"LATER", b"")
            assert [row[0] for row in moved] == ["evaluated", "restored"], moved
            assert moved[1][1:] == reached[1][1:] and moved[0][1] != cold[0][1]
            assert len({a_pid, b_pid, c_pid, d_pid}) == 4
            print(profile, scope or "default", "proved bounded reuse and precise newly reached work", flush=True)


def bounded_admission_parity(binary, incumbent):
    """The packaged default does not fall back when its bound owner is absent."""
    binary, incumbent = (Path(path).absolute() for path in (binary, incumbent))
    with tempfile.TemporaryDirectory(prefix="wosy-bounded-admission-", dir=binary.parents[2]) as tmp:
        base = Path(tmp)
        (base / "bin").mkdir()
        without_owner = base / "bin/wosy"
        os.link(binary, without_owner)
        project = base / "project"
        source = fixture(project, "true", nested=True, single=True)
        source.write_text("""%%start
i32 before = 5 + 7;
core.require(before == 12, { .stdout = ""; .stderr = ""; .code = 9; .files = []; });
%%end
""")
        def run(cli, args):
            result = subprocess.run([cli, *args], cwd=project, capture_output=True, timeout=30)
            return result.returncode, result.stdout, result.stderr
        for profile in ("dev", "wasm"):
            args = ["check", "app", "--profile", profile]
            assert run(binary, args) == run(incumbent, args) == (0, b"", b"")
            denied = run(without_owner, args)
            assert denied[0] == 2 and denied[1] == b"" and b"cannot open the packaged companion" in denied[2]
            # The same canonical load error formatter uses the requested cap.
            before = source.read_text()
            source.write_text("%%start\nthis = ;\nother = ;\n%%end\n")
            try:
                for flags in ([], ["--max-errors", "2"]):
                    oracle = run(incumbent, args+flags)
                    assert oracle[0] == 2 and b"S0001" in oracle[2], oracle
                    assert run(binary, args+flags) == oracle
            finally:
                source.write_text(before)


def observe_queries(binary, incumbent):
    bounded_query_reuse(binary, incumbent)
    proof_reuse(binary, incumbent)
    proof_reuse(binary, incumbent, boolean=True)
    proof_reuse(binary, incumbent, boolean=True, floating=True)
    reached_boolean_atoms(binary, incumbent)
    equivalent_primitive_inputs(binary, incumbent)


if __name__ == "__main__":
    binary, incumbent = sys.argv[1:3]
    options = sys.argv[3:]
    observed = options[options.index("--observe-reuse-bin") + 1] if "--observe-reuse-bin" in options else None
    if "--observations-only" in options:
        assert observed, "an instrumented image is required for observations-only"
        observe_queries(observed, incumbent)
    else:
        main(binary, incumbent)
        reject_modified_install(binary)
        proof_parity(binary, incumbent)
        contextual_boolean_parity(binary, incumbent)
        if observed or "--observe-reuse" in options:
            observe_queries(observed or binary, incumbent)
        if observed or "--include-lifecycle" in options:
            standard_command_lifecycle(binary, incumbent)
        malformed_parity(binary, incumbent)
        bounded_admission_parity(binary, incumbent)
        standard_command_parity(binary, incumbent)
        print("installed Check custody, diagnostic parity and requested public lifecycle tests passed")
