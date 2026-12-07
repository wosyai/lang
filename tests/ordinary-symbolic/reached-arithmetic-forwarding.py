"""Check a real initialized call through one or two typed pure forwarding edges."""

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
    ("x + y", 200),
    ("x * 99 + y", 10000),
    ("x * y", 10000),
)
count = 0
for layout in ("native", "wasm-wasip1"):
    for boundary in ("same-file", "module", "dependency"):
        with tempfile.TemporaryDirectory(prefix="dev3-symbolic-arithmetic-forwarding-") as directory:
            root = Path(directory)
            package(root, "app", layout,
                    '[dependencies.dep]\npath = "dep"' if boundary == "dependency" else "")
            if boundary == "dependency":
                package(root / "dep", "dep", layout)
            app = root / "src/main.w"
            for expr, maximum in operations:
                provider = f"i32(i32,i32) math = fn(x,y) {{ {expr} }};\n"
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
                for relay in (False, True):
                    forwarded_prefix, forwarded_call = prefix, call
                    if relay:
                        forwarded_prefix += (
                            f"i32(i32,i32) middle = fn(m,n) {{ i32 forwarded = {call}(m,n); forwarded }};\n"
                        )
                        forwarded_call = "middle"
                    for cap in (maximum, maximum - 1):
                        app.write_text(
                            f"%%start\n{forwarded_prefix}i32(i32,i32) wrap = fn(a,b) {{ i32 result = {forwarded_call}(a,b); result }};\n"
                            f"proof consumer_range for wrap(a,b) -> (out)\n"
                            f"    where ({domain}) ensures (out <= {cap}) {{}}\ni32 actual = wrap(100,100);\n"
                            f'core.require(actual == {maximum}, {{ .stdout = ""; .stderr = "ACTUAL"; .code = 53; .files = []; }});\n'
                            "%%end\n",
                            encoding="utf-8",
                        )
                        for scope in ((), ("--declared-package",), ("--main-flow-only",)):
                            pair = []
                            for quota in ((), ("--all-errors",)):
                                proc = subprocess.run(
                                    [cli, "check", *scope, *quota], cwd=root,
                                    capture_output=True, text=True, timeout=15,
                                )
                                assert not list(root.rglob(".wosy/artifacts")), "Check must not build"
                                pair.append((proc.returncode, proc.stdout, proc.stderr))
                                count += 1
                            label = (layout, boundary, relay, cap, scope, pair)
                            assert pair[0] == pair[1], label
                            code, stdout, diagnostics = pair[0]
                            if cap == maximum:
                                assert (code, stdout, diagnostics) == (0, "", ""), label
                            else:
                                assert code == 1 and not stdout and "proof consumer_range" in diagnostics, label
                                assert f"returned {maximum}" in diagnostics, label
print(f"PASS {count} original reached scalar forwarding calls")
