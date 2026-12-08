"""Each selected contextual lexical place belongs to its original scope, even without a write."""
from itertools import product
from pathlib import Path
import subprocess
import sys
import tempfile

cli = Path(sys.argv[1]).resolve(strict=True)
manifest = Path(__file__).with_name("exact-local-array-cells-quota.py").read_text().split('manifest = """', 1)[1].split('"""', 1)[0]
program = """%%start
unit(u8) observe=fn(start) {
  u8 core.context.count=start;
  if(start>0) {
    SHADOW
    UPDATE
    u8 inside=core.context.count;
    core.require(inside==INNER,{.stdout="";.stderr="INNER-POSITION";.code=87;.files=[];});
  };
  u8 outer=core.context.count;
  core.require(outer==OUTER,{.stdout="";.stderr="OUTER-POSITION";.code=88;.files=[];});
};
observe(ARG);
%%end"""
cases = (
    ("u8 core.context.count=20;", "", 4, 20, 4, 0, b""),
    ("u8 core.context.count=20;", "", 4, 4, 4, 87, b"INNER-POSITION"),
    ("u8 core.context.count=20;", "", 4, 20, 20, 88, b"OUTER-POSITION"),
    ("u8 core.context.count=20;", "core.context.count=core.context.count+1;", 4, 21, 4, 0, b""),
    ("u8 core.context.count=20;", "core.context.count=core.context.count+1;", 4, 21, 21, 88, b"OUTER-POSITION"),
    ("", "core.context.count=core.context.count+1;", 4, 5, 5, 0, b""),
    ("", "core.context.count=core.context.count+1;", 4, 5, 4, 88, b"OUTER-POSITION"),
    ("u8 core.context.count=20;", "", 0, 4, 0, 0, b""),
)
for target, case, scope, quota in product(
    ("native", "wasm-wasip1"), cases, ((), ("--main-flow-only",), ("--declared-package",)),
    ((), ("--max-errors", "2"), ("--all-errors",)),
):
    shadow, update, arg, inner, outer, code, stderr = case
    source = program.replace("SHADOW", shadow).replace("UPDATE", update).replace("==INNER", f"=={inner}").replace("==OUTER", f"=={outer}").replace("observe(ARG)", f"observe({arg})")
    with tempfile.TemporaryDirectory(prefix="dev3-context-shadow-identity-") as temp:
        root = Path(temp)
        (root / "src").mkdir()
        (root / "wosy.toml").write_text(manifest.format(output=target))
        (root / "src/main.w").write_text(source)
        actual = subprocess.run([cli, "check", *scope, *quota], cwd=root, capture_output=True, timeout=20)
        assert (actual.returncode, actual.stdout, actual.stderr) == (code, b"", stderr), (target, case, scope, quota, actual)
        assert not list(root.rglob("artifact-manifest.json")), (target, case)
print("144 scoped contextual identity cases distinguish replacements, updates and restoration")

direct_context = """%%start
unit(u8) observe=fn(start) {
  u8 core.context.count=start;
  if(start>0) {
    SHADOW
    UPDATE
    core.require(INNER,{.stdout="";.stderr="INNER-POSITION";.code=87;.files=[];});
  };
  core.require(OUTER,{.stdout="";.stderr="OUTER-POSITION";.code=88;.files=[];});
};
observe(4);
%%end"""
direct_cases = (
    ("u8 core.context.count=20;", "", "core.context.count!=start", "start==core.context.count", 0, b""),
    ("u8 core.context.count=20;", "", "core.context.count==start", "start==core.context.count", 87, b"INNER-POSITION"),
    ("u8 core.context.count=20;", "core.context.count=core.context.count+1;", "core.context.count!=start", "start!=core.context.count", 88, b"OUTER-POSITION"),
    ("", "core.context.count=core.context.count+1;", "core.context.count>start", "start<core.context.count", 0, b""),
)
for target, case, scope, quota in product(
    ("native", "wasm-wasip1"), direct_cases, ((), ("--main-flow-only",), ("--declared-package",)),
    ((), ("--max-errors", "2"), ("--all-errors",)),
):
    shadow, update, inner, outer, code, stderr = case
    source = direct_context.replace("SHADOW", shadow).replace("UPDATE", update).replace("(INNER,", f"({inner},").replace("(OUTER,", f"({outer},")
    with tempfile.TemporaryDirectory(prefix="dev3-context-shadow-direct-") as temp:
        root = Path(temp)
        (root / "src").mkdir()
        (root / "wosy.toml").write_text(manifest.format(output=target))
        (root / "src/main.w").write_text(source)
        actual = subprocess.run([cli, "check", *scope, *quota], cwd=root, capture_output=True, timeout=20)
        assert (actual.returncode, actual.stdout, actual.stderr) == (code, b"", stderr), (target, case, scope, quota, actual)
        assert not list(root.rglob("artifact-manifest.json")), (target, case)
print("72 typed direct contextual comparisons retain active and restored places")
