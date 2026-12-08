"""An independently declared provider theorem never becomes a premise of its caller."""

from pathlib import Path
import subprocess
import sys
import tempfile

cli = Path(sys.argv[1]).resolve(strict=True)


def package(path, name, layout, extra=""):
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
{extra}
""", encoding="utf-8")


domain = "a >= 0 && a <= 100 && b >= 0 && b <= 100"
operations = (
    ("sum", "a + b", 200),
    ("scale", "a * 99 + b", 10000),
    ("product", "a * b", 10000),
)
count = 0
unsupported = []
for layout in ("native", "wasm-wasip1"):
    for boundary in ("same-file", "module", "dependency"):
        with tempfile.TemporaryDirectory(prefix="dev3-positive-scalar-") as directory:
            root = Path(directory)
            package(root, "app", layout,
                    '[dependencies.dep]\npath = "dep"' if boundary == "dependency" else "")
            if boundary == "dependency":
                package(root / "dep", "dep", layout)
            app = root / "src/main.w"
            for name, expr, maximum in operations:
                for bad_provider in (False, True):
                    provider = (
                        f"i32(i32,i32) math = fn(x,y) {{ {expr.replace('a', 'x').replace('b', 'y')} }};\n"
                        f"proof provider_range for math(x,y) -> (out) where (x >= 0 && x <= 100 && y >= 0 && y <= 100) ensures (out <= {maximum - int(bad_provider)}) {{}}\n"
                    )
                    context = {
                        "same-file": (provider, "math"),
                        "module": ('p = namespace app "math.w";\n', "p.math"),
                        "dependency": ('p = namespace dep "main.w";\n', "p.math"),
                    }
                    if boundary == "module":
                        (root / "src/math.w").write_text(f"%%start\n{provider}%%end\n", encoding="utf-8")
                    if boundary == "dependency":
                        (root / "dep/src/main.w").write_text(f"%%start\n{provider}%%end\n", encoding="utf-8")
                    prefix, call = context[boundary]
                    for verdict, cap in (("valid", maximum), ("mismatch", maximum - 1)):
                        app.write_text(
                            f"%%start\n{prefix}i32(i32,i32) wrap = fn(a,b) {{ i32 result = {call}(a,b); result }};\n"
                            f"proof consumer_range for wrap(a,b) -> (out)\n"
                            f"    where ({domain}) ensures (out <= {cap}) {{}}\n%%end\n",
                            encoding="utf-8",
                        )
                        for scope in ("--declared-package", "--dependencies", "--main-flow-only"):
                            required = set()
                            if scope != "--main-flow-only":
                                if bad_provider and (boundary != "dependency" or scope == "--dependencies"):
                                    required.add(b"provider_range")
                                if verdict == "mismatch":
                                    required.add(b"consumer_range")
                            for quota in ((), ("--all-errors",)):
                                proc = subprocess.run(
                                    [cli, "check", scope, *quota], cwd=root, capture_output=True, timeout=15,
                                )
                                assert not list(root.rglob(".wosy/artifacts")), "Check must not build"
                                count += 1
                                actual = {p for p in (b"provider_range", b"consumer_range") if p in proc.stderr}
                                covered = actual == required if quota else (
                                    len(actual) == bool(required) and actual <= required)
                                if proc.returncode != int(bool(required)) or not covered:
                                    unsupported.append((layout,boundary,name,bad_provider,verdict,scope,quota,proc.returncode,proc.stderr))
assert not unsupported, f"{count} checks; unexpected case groups: {unsupported}"
print(f"PASS {count} independent and isolated scalar provider obligations")
