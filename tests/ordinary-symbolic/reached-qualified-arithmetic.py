"""Check a reached arithmetic proof in another module of the same package."""

from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess
import sys

cli = Path(sys.argv[1]).resolve(strict=True)
manifest = """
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
"""

def package(root, name, layout):
    (root / "src").mkdir(parents=True)
    (root / "wosy.toml").write_text(manifest.format(name=name, layout=layout), encoding="utf-8")

checks = 0
for layout in ("native", "wasm-wasip1"):
    for topology in ("same source", "same package"):
        with TemporaryDirectory() as directory:
            root = Path(directory)
            package(root, "app", layout)
            for cap in (200, 199):
                provider = f"""i32(i32,i32) compute = fn(a,b) {{ a+b }};
proof wanted for compute(a,b) -> (out)
  where (a >= 0 && a <= 100 && b >= 0 && b <= 100) ensures (out <= {cap}) {{}}
"""
                if topology == "same package":
                    (root / "src/math.w").write_text(f"%%start\n{provider}%%end\n", encoding="utf-8")
                    prefix, call = 'math = namespace app "math.w";', "math.compute"
                else:
                    prefix, call = provider, "compute"
                (root / "src/main.w").write_text(f"""%%start
{prefix}
i32 value = {call}(100,100);
core.require(value == 200, {{ .stdout = ""; .stderr = "wrong value"; .code = 90; .files = []; }});
%%end
""", encoding="utf-8")
                for scope in ((), ("--declared-package",), ("--main-flow-only",)):
                    pair = []
                    for quota in ((), ("--all-errors",)):
                        p = subprocess.run(
                            [cli, "check", *scope, *quota], cwd=root,
                            capture_output=True, text=True, timeout=15,
                        )
                        assert not (root / ".wosy/artifacts").exists(), "Check must not build"
                        pair.append((p.returncode, p.stdout, p.stderr))
                        checks += 1
                    assert pair[0] == pair[1], (layout, topology, cap, scope, pair)
                    code, out, err = pair[0]
                    if cap == 200:
                        assert pair[0] == (0, "", ""), pair
                    else:
                        assert code == 1 and not out and "proof wanted" in err and "wrong value" not in err, pair
print(f"PASS {checks} qualified arithmetic Check cases")
