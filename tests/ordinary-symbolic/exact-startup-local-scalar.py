"""Qualify reached local scalar values without switching Check modes."""

import subprocess
import sys
import tempfile
from pathlib import Path
CLI = Path(sys.argv[1]).resolve(strict=True)
MANIFEST = '''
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
output = "{output}"
builder = "never"
run_runner = "never"
[targets.app.profiles.dev]
main_artifact = "main"
'''
PROGRAMS = {
    "integer": ("""%%start
i8(i8) leaf = fn(n) { i8 copy = n; copy };
unit(i8) check = fn(n) {
    i8 copy = n;
    i8 result = leaf(copy);
    core.require(result == 3, { .stdout = ""; .stderr = "INTEGER"; .code = 60; .files = []; });
};
check(2);
%%end""", "check(2)", "check(3)", (60, "INTEGER")),
    "boolean": ("""%%start
bool() ready = fn { true };
unit() check = fn {
    bool result = ready();
    core.require(!result, { .stdout = ""; .stderr = "BOOLEAN"; .code = 133; .files = []; });
};
check();
%%end""", "core.require(!result", "core.require(result", (133, "BOOLEAN")),
    "boolean-child-obligation": ("""%%start
bool(i8) ready = fn(entry) {
    core.require(entry == 0, { .stdout = ""; .stderr = "CHILD"; .code = 134; .files = []; });
    true
};
unit(i8) check = fn(entry) {
    bool result = ready(entry);
    core.require(result, { .stdout = ""; .stderr = "PARENT"; .code = 135; .files = []; });
};
check(1);
%%end""", "check(1)", "check(0)", (134, "CHILD")),
}
for output in ("native", "wasm-wasip1"):
    with tempfile.TemporaryDirectory(prefix="dev3-startup-local-scalar-") as directory:
        root = Path(directory)
        (root / "src").mkdir()
        (root / "wosy.toml").write_text(MANIFEST.format(output=output), encoding="utf-8")
        for label, (program, bad, good, failing) in PROGRAMS.items():
            for scope in ("--main-flow-only", "--declared-package"):
                for flags in ([], ["--all-errors"]):
                    for correct in (False, True):
                        (root / "src/main.w").write_text(program.replace(bad, good) if correct else program, encoding="utf-8")
                        result = subprocess.run([CLI, "check", scope, *flags], cwd=root,
                                                capture_output=True, text=True, timeout=15)
                        expected = (0, "") if correct else failing
                        assert (result.returncode, result.stderr) == expected and not result.stdout, \
                            (label, output, correct, scope, flags, expected, result)
                        assert {str(p.relative_to(root)) for p in root.rglob("*")} == {
                            "src", "src/main.w", "wosy.toml",
                        }, "activity-free Check must not materialize files"
                        print("PASS", label, output, correct, scope, flags, flush=True)
