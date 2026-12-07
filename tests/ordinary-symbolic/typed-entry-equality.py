"""A typed proof entry equality preserves the original shared coordinate."""

from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess
import sys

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
cases = (
    ("a,b", "a-b", "a == b", "out == 0", (), None),
    ("a,b", "a-b", "a == b && a >= -100 && a <= 100 && b >= -50 && b <= 50", "out != 0", (), 0),
    ("a,b", "a+b", "a == b && a >= -100 && a <= 100 && b >= -50 && b <= 50", "out <= 100", (), None),
    ("a,b", "a+b", "a == b && a >= -100 && a <= 100 && b >= -50 && b <= 50", "out < 100", (), 100),
    ("a,b", "a-b", "a == b && a >= 100 && a <= 200 && b >= -50 && b <= 50", "out == 999", (), None),
    ("a,b", "a-b", "a == b", "out != 0", (10, 10), 0),
    ("a,b", "a-b", "a == b", "out == 999", (10, 9), None),
    ("a,b,c", "a+b+c", "a == b && b == c && b >= -50 && b <= 50 && a >= -100 && a <= 100 && c >= -200 && c <= 200", "out <= 150", (), None),
    ("a,b,c", "a+b+c", "a == b && b == c && b >= -50 && b <= 50 && a >= -100 && a <= 100 && c >= -200 && c <= 200", "out < 150", (), 150),
    ("a,b,c", "a+b+c", "a == b && b == c", "out < 150", (50, 50, 50), 150),
    ("a,b,c", "a+b+c", "a == b && b == c", "out == 999", (50, 49, 50), None),
)
count = 0
for layout in ("native", "wasm-wasip1"):
    with TemporaryDirectory(prefix="wosy-relational-typed-entry-") as directory:
        root = Path(directory)
        (root / "src").mkdir()
        (root / "wosy.toml").write_text(manifest.format(layout=layout), encoding="utf-8")
        for names, body, guard, goal, concrete, witness in cases:
            types = ",".join("i32" for _ in names.split(","))
            token = ",".join(str(value) for value in concrete)
            value = (sum(concrete) if "+" in body else concrete[0] - concrete[1]) if concrete else None
            call = f"""
i32 actual = math({token});
core.require(actual == {value}, {{ .stdout = ""; .stderr = "ACTUAL"; .code = 53; .files = []; }});
""" if concrete else ""
            (root / "src/main.w").write_text(
                f"""%%start
i32({types}) math = fn({names}) {{ {body} }};
proof correlated_formals for math({names}) -> (out)
    where ({guard}) ensures ({goal}) {{}}
{call}
%%end
""", encoding="utf-8",
            )
            for scope in ((), ("--declared-package",), ("--main-flow-only",)):
                pair = []
                for quota in ((), ("--all-errors",)):
                    p = subprocess.run([cli, "check", *scope, *quota], cwd=root, capture_output=True,
                                       text=True, timeout=15)
                    pair.append((p.returncode, p.stdout, p.stderr))
                    assert not list(root.rglob(".wosy/artifacts")), "Check must not build"
                    count += 1
                label = (layout, names, body, guard, goal, concrete, scope, pair)
                assert pair[0] == pair[1], label
                code, stdout, diagnostic = pair[0]
                if witness is not None and (concrete or scope != ("--main-flow-only",)):
                    assert code == 1 and not stdout and "proof correlated_formals" in diagnostic, label
                    assert (f"returned {witness}" if concrete else f"can return {witness}") in diagnostic, label
                else:
                    assert (code, stdout, diagnostic) == (0, "", ""), label
print(f"PASS {count} typed entry-equality contracts and exact actual controls")
