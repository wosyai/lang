"""Check preserves authored scalar report order and first reported exit code."""

from pathlib import Path
import subprocess
import sys
import tempfile

cli = Path(sys.argv[1]).resolve()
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
output = "{output}"
builder = "never"
run_runner = "never"
[targets.app.profiles.dev]
main_artifact = "main"
"""
reports = ((73, "first"), (42, "second"), (61, "third"))
def definition(clauses):
    lines = ["unit(i8) inspect = fn(n) {"]
    for limit, (code, label) in clauses:
        lines.append(
            f'    core.require(n < {limit}, {{ .stdout = ""; .stderr = "{label}"; '
            f'.code = {code}; .files = []; }});'
        )
    return "\n".join([*lines, "};"])


clauses = tuple(enumerate(reports, 1))
forward = definition(clauses)
cases = {
    "forward": (forward, 3, reports),
    "reverse": (definition(reversed(clauses)), 3, reports[::-1]),
    "one": (forward, 1, reports[:1]),
    "none": (forward, 0, ()),
}
count = 0
for output in ("native", "wasm-wasip1"):
    with tempfile.TemporaryDirectory(prefix="dev3-scalar-report-order-") as directory:
        root = Path(directory)
        (root / "src").mkdir()
        (root / "wosy.toml").write_text(manifest.format(output=output), encoding="utf-8")
        for name, (definition, argument, expected) in cases.items():
            (root / "src/main.w").write_text(
                f"%%start\n{definition}\ninspect({argument});\n%%end\n", encoding="utf-8",
            )
            for scope in ((), ("--main-flow-only",), ("--declared-package",)):
                for quota in ((), ("--all-errors",)):
                    completed = subprocess.run(
                        [cli, "check", *scope, *quota], cwd=root, capture_output=True, timeout=15,
                    )
                    visible = expected if quota else expected[:1]
                    want = (expected[0][0] if expected else 0, b"",
                            "".join(label for _, label in visible).encode())
                    observed = (completed.returncode, completed.stdout, completed.stderr)
                    assert observed == want, (name, output, scope, quota, observed, want)
                    assert not (root / ".wosy/artifacts").exists(), "Check must not build"
                    count += 1
print(f"PASS {count} scalar report ordering cases", flush=True)
