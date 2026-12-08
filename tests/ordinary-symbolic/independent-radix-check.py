"""Exercise exact arithmetic proofs on disjoint full-width integer arguments."""
from itertools import product
from pathlib import Path
import subprocess
import sys
import tempfile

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


def report(code, label):
    return f'{{ .stdout = ""; .stderr = "{label}"; .code = {code}; .files = []; }}'


with tempfile.TemporaryDirectory(prefix="dev3-independent-radix-") as directory:
    root = Path(directory)
    (root / "src").mkdir()
    count = 0
    for target, signed, shape in product(("native","wasm-wasip1"), (True, False),
                                        ("orders", "failures", "repeat", "three")):
        ty = "i64" if signed else "u64"
        (root / "wosy.toml").write_text(manifest.format(output=target), encoding="utf-8")
        reject = report(199, "IMPOSSIBLE")
        first = report(196, "FIRST")
        second = report(197, "SECOND")
        predicate = "left_page <= left && right_page <= right"
        grounds = "".join(f"core.narrow({name} >= 0, {reject}); " for name in ("left","right","third")) if signed else ""
        tail = {
            "orders": f"""core.require({predicate}, {reject});
                          core.require(left_offset >= 0 && left_offset < 4, {reject});
                          core.require(right_offset >= 0 && right_offset < 8, {reject});""",
            "failures": f"""core.require({predicate}, {reject});
                            core.require(left_page >= left || right_page >= right, {first});
                            core.require(left_offset >= 4, {second});""",
            "repeat": f"""{ty} left_page_again = left / 4;
                          core.require(left_page_again == left_page && right_page <= right, {reject});""",
            "three": f"""{ty} third_page = third / 16;
                         core.require(left_page <= left && right_page <= right && third_page <= third, {reject});""",
        }[shape]
        (root / "src/main.w").write_text(f"""%%start
unit({ty},{ty},{ty}) digits = fn(left,right,third) {{
    {grounds}
        {ty} left_page = left / 4;
        {ty} left_offset = left % 4;
        {ty} right_page = right / 8;
        {ty} right_offset = right % 8;
        core.require(third >= 0, {reject});
        core.require(left_offset < 4 && right_offset < 8, {reject});
        {tail}
}};
%%end""", encoding="utf-8")
        scopes = ((), ("--main-flow-only",), ("--declared-package",))
        quotas = ((), ("--max-errors", "2"), ("--all-errors",))
        for scope, quota in product(scopes, quotas):
            proc = subprocess.run([cli, "check", *scope, *quota], cwd=root, capture_output=True, timeout=20)
            expected = (0, b"", b"") if scope or shape != "failures" else (196,b"",b"FIRST" + (b"SECOND" if quota else b""))
            if scope == ("--declared-package",) and shape == "failures":
                expected = (196,b"",b"FIRST" + (b"SECOND" if quota else b""))
            assert (proc.returncode, proc.stdout, proc.stderr) == expected, (target, signed, shape, scope, quota, proc)
            count += 1
print(f"{count} ordinary full-width radix checks preserve independent arithmetic and authored quotas")
