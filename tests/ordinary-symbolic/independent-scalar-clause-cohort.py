"""Independent guarded scalar clauses use the same real typed calls."""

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
count = 0
for layout in ("native", "wasm-wasip1"):
    with TemporaryDirectory(prefix="wosy-vacuous-arithmetic-") as directory:
        root = Path(directory)
        (root / "src").mkdir()
        (root / "wosy.toml").write_text(manifest.format(layout=layout), encoding="utf-8")
        for guard in ("false", "a >= 0 && a < 0 && b >= 0 && b <= 10", "a > 100 && a <= 100 && b == 0"):
            for scenario in ("sibling-pass", "sibling-fail", "reached-pass", "reached-fail", "guard-excluded"):
                actual = scenario in ("reached-pass", "reached-fail", "guard-excluded")
                argument = 101 if scenario == "guard-excluded" else 100
                calls = (
                    f"i32 actual = math({argument},100);\n"
                    "core.require(actual >= 200, { .stdout = \"\"; .stderr = \"ACTUAL\"; .code = 53; .files = []; });\n"
                ) if actual else ""
                cap = 200 if scenario.endswith("-pass") else 199
                sibling = f"""
proof live_domain for math(a,b) -> (out)
    where (a >= 0 && a <= 100 && b >= 0 && b <= 100) ensures (out <= {cap}) {{}}
"""
                (root / "src/main.w").write_text(
                    f"""%%start
i32(i32,i32) math = fn(a,b) {{ a+b }};
proof empty_domain for math(a,b) -> (out)
    where ({guard}) ensures (out == 999) {{}}
{sibling}
{calls}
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
                    label = (layout, guard, scenario, scope, pair)
                    assert pair[0] == pair[1], label
                    code, out, diagnosis = pair[0]
                    must_fail = scenario == "reached-fail" or (
                        scenario == "sibling-fail" and scope != ("--main-flow-only",)
                    )
                    if must_fail:
                        assert code == 1 and not out and "proof live_domain" in diagnosis, label
                        assert "proof empty_domain" not in diagnosis, label
                        witness = "returned 200" if actual else "can return 200"
                        assert witness in diagnosis, label
                    else:
                        assert (code, out, diagnosis) == (0, "", ""), label
print(f"PASS {count} independent sibling pure clauses and guarded actual paths")
