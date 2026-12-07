"""Boolean entries and published diagnostics are the same with and without a quota."""

from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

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
state_false = b'{"type":{"kind":"bool"},"value":false}\n'
state_true = b'{"type":{"kind":"bool"},"value":true}\n'
predicate = """
unit(bool) check = fn(flag) {
    core.require(flag, { .stdout = ""; .stderr = "FIRST"; .code = 163;
        .files = [{ .path = "first.json"; .state = flag; }]; });
};
"""
both_declarations = predicate + """
unit(bool) other = fn(flag) {
    core.require(false, { .stdout = "SECOND-OUT"; .stderr = "SECOND"; .code = 167;
        .files = [{ .path = "second.json"; .state = flag; }]; });
};
"""
two_roots = both_declarations + "check(false);\nother(true);"
reversed_roots = both_declarations + "other(true);\ncheck(false);"

count = 0
for layout in ("native", "wasm-wasip1"):
    for scope in ((), ("--declared-package",), ("--main-flow-only",)):
        for quota in ((), ("--all-errors",)):
            for program, code, stdout, stderr, files in (
                (predicate, 0 if scope == ("--main-flow-only",) else 163, b"",
                 b"" if scope == ("--main-flow-only",) else b"FIRST",
                 {} if scope == ("--main-flow-only",) else {"first.json": state_false}),
                (predicate + "check(false);", 163, b"", b"FIRST", {"first.json": state_false}),
                (predicate + "check(true);", 0, b"", b"", {}),
                (two_roots, 163, b"SECOND-OUT" if quota else b"", b"FIRSTSECOND" if quota else b"FIRST",
                 {"first.json": state_false, "second.json": state_true} if quota else {"first.json": state_false}),
                (reversed_roots, 167, b"SECOND-OUT", b"SECONDFIRST" if quota else b"SECOND",
                 {"first.json": state_false, "second.json": state_true} if quota else {"second.json": state_true}),
            ):
                with TemporaryDirectory(prefix="wosy-bool-unit-quota-") as directory:
                    root = Path(directory)
                    (root / "src").mkdir()
                    (root / "wosy.toml").write_text(manifest.format(layout=layout), encoding="utf-8")
                    (root / "src/main.w").write_text(f"%%start\n{program}\n%%end\n", encoding="utf-8")
                    result = subprocess.run([cli, "check", *scope, *quota], cwd=root, capture_output=True, timeout=15)
                    actual = {p.name: p.read_bytes() for p in (root / ".wosy/outputs/check").glob("*.json")}
                    assert (result.returncode, result.stdout, result.stderr, actual) == (code, stdout, stderr, files), (
                        layout, scope, quota, program, result, actual)
                    assert not list(root.rglob(".wosy/artifacts")), (layout, scope, quota)
                    count += 1
print(f"PASS {count} Boolean Unit authored quota checks")
