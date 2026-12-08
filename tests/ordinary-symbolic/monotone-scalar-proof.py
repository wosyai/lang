"""Check a positive-domain scalar increment and its exact mismatch witness."""

from pathlib import Path
import subprocess
import sys
import tempfile

cli = Path(sys.argv[1]).resolve(strict=True)


def package(path, name, layout, dependencies=""):
    (path / "src").mkdir(parents=True)
    (path / "wosy.toml").write_text(f"""
[package]
name = "{name}"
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
{dependencies}
""", encoding="utf-8")


def provider(name, cap):
    return (
        f"u32(u32) advance = fn(a) {{ u32 value = a + 1; value }};\n"
        f"proof {name} for advance(a) -> (out)\n"
        f"    where (a <= 100) ensures (out <= {cap}) {{}}\n"
    )


def source(path, body):
    path.write_text(f"%%start\n{body}%%end\n", encoding="utf-8")


checks = 0
for layout in ("native", "wasm-wasip1"):
    for boundary in ("local", "dependency"):
        with tempfile.TemporaryDirectory(prefix="dev3-monotone-scalar-") as directory:
            root = Path(directory)
            dependencies = '[dependencies.dep]\npath = "dep"' if boundary == "dependency" else ""
            package(root, "app", layout, dependencies)
            if boundary == "dependency":
                package(root / "dep", "dep", layout)
            for mismatch in ("none", "consumer", "provider") if dependencies else ("none", "local"):
                app = root / "src/main.w"
                if dependencies:
                    dep = root / "dep/src/main.w"
                    source(dep, provider("provider_range", 100 if mismatch == "provider" else 101))
                    consumer_cap = 100 if mismatch == "consumer" else 101
                    source(
                        app,
                        'p = namespace dep "main.w";\n'
                        "u32(u32) wrap = fn(a) { u32 result = p.advance(a); result };\n"
                        "proof consumer_range for wrap(a) -> (out)\n"
                        f"    where (a <= 100) ensures (out <= {consumer_cap}) {{}}\n",
                    )
                else:
                    source(app, provider("local_range", 100 if mismatch == "local" else 101))
                pair = []
                scope = "--dependencies" if dependencies else "--declared-package"
                for quota in ((), ("--all-errors",)):
                    result = subprocess.run(
                        [cli, "check", scope, *quota], cwd=root,
                        capture_output=True, timeout=15,
                    )
                    record = (result.returncode, result.stdout, result.stderr)
                    pair.append(record)
                    if mismatch == "none":
                        assert record == (0, b"", b""), (layout, boundary, mismatch, quota, record)
                    else:
                        assert result.returncode == 1 and not result.stdout, record
                        assert f"proof {mismatch}_range".encode() in result.stderr, record
                        assert b"symbolic call can return 101" in result.stderr, record
                        assert b"symbolic call entry: a = 100" in result.stderr, record
                    assert not list(root.rglob(".wosy/artifacts")), "Check must not build"
                    checks += 1
                    if dependencies and mismatch == "provider":
                        # A separate dependency theorem is not enrolled in
                        # the current-package scope; the caller still checks.
                        local = subprocess.run(
                            [cli, "check", "--declared-package", *quota],
                            cwd=root, capture_output=True, timeout=15,
                        )
                        assert (local.returncode, local.stdout, local.stderr) == (0,b"",b""), local
                        checks += 1
                assert pair[0] == pair[1], (layout, boundary, mismatch, pair)
print(f"PASS {checks} positive scalar contracts and precise mismatch diagnostics")
