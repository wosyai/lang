"""A scalar rank transfer must not flatten distinct authored histories."""
from pathlib import Path
from itertools import product
import json
import subprocess
import sys
import tempfile

cli = Path(sys.argv[1]).resolve(strict=True)
fixtures = Path(sys.argv[2]).resolve(strict=True) if len(sys.argv) > 2 else Path(__file__).parent
manifest = (fixtures / "exact-local-array-cells-quota.py").read_text().split('manifest = """', 1)[1].split('"""', 1)[0]
single = '{.stdout="";.stderr="R";.code=116;.files=[{.path="early.json";.state=n;}];}'
# Distinct witnesses must not write different bytes to the same
# authored path in one Check. The quota test counts the diagnostics;
# the separate exact-state test pins one depth for file publication.
multi = '{.stdout="";.stderr="R";.code=116;.files=[];}'
later = '{.stdout="";.stderr="L";.code=117;.files=[{.path="later.json";.state=n;}];}'

count = 0
for target, signed, quota, scope in product(
    ("native", "wasm-wasip1"), (False, True),
    ((), ("--max-errors", "2"), ("--all-errors",)), ((), ("--declared-package",)),
):
    ty = "i8" if signed else "u8"
    guard = "n>=-3 && n<=0" if signed else "n>=1 && n<=3"
    early = single if signed else multi
    program = f"""%%start
{ty}({ty}) walk=fn(n){{if(n>0){{walk(n-1)}}else{{8}}}};
unit({ty}) inspect=fn(n){{
    {ty} y=walk(n);
    if({guard}){{core.require(y!=8,{early});}};
    if(n==4){{core.require(y!=8,{later});}};
}};
%%end"""
    with tempfile.TemporaryDirectory(prefix="dev3-ordinary-ranked-histories-") as temp:
        project = Path(temp)
        (project / "src").mkdir()
        (project / "src/main.w").write_text(program)
        (project / "wosy.toml").write_text(manifest.format(output=target))
        r = subprocess.run([cli, "check", *scope, *quota], cwd=project, capture_output=True, timeout=30)
        expected = ({(): b"R", ("--max-errors", "2"): b"RL", ("--all-errors",): b"RL"} if signed else
                    {(): b"R", ("--max-errors", "2"): b"RR", ("--all-errors",): b"RRRL"})[quota]
        assert (r.returncode, r.stdout, r.stderr) == (116, b"", expected), (target, signed, scope, quota, r)
        out = project / ".wosy/outputs/check"
        if signed:
            snapshot = json.loads((out / "early.json").read_text())
            assert snapshot == {"type": {"kind": ty},
                "value": {"kind": "range", "minimum": -3, "maximum": 0}}, snapshot
        assert (out / "later.json").is_file() == (b"L" in expected), r
        assert not list(project.rglob("artifact-manifest.json"))
        count += 1
for target, quota in product(("native", "wasm-wasip1"), ((), ("--max-errors", "2"), ("--all-errors",))):
    with tempfile.TemporaryDirectory(prefix="dev3-ordinary-ranked-witness-") as temp:
        project = Path(temp)
        (project / "src").mkdir()
        (project / "src/main.w").write_text(f"""%%start
u8(u8) walk=fn(n){{if(n>0){{walk(n-1)}}else{{8}}}};
unit(u8) inspect=fn(n){{u8 y=walk(n); if(n==2){{core.require(y!=8,{single});}};}};
%%end""")
        (project / "wosy.toml").write_text(manifest.format(output=target))
        r = subprocess.run([cli, "check", *quota], cwd=project, capture_output=True, timeout=30)
        assert (r.returncode, r.stdout, r.stderr) == (116, b"", b"R"), (target, quota, r)
        out = project / ".wosy/outputs/check"
        assert json.loads((out / "early.json").read_text()) == {"type":{"kind":"u8"},"value":2}, r
        count += 1
for target, correlated, quota, scope in product(
    ("native", "wasm-wasip1"), (False, True),
    ((), ("--max-errors", "2"), ("--all-errors",)), ((), ("--declared-package",)),
):
    with tempfile.TemporaryDirectory(prefix="dev3-ordinary-binary-depths-") as temp:
        project = Path(temp)
        (project / "src").mkdir()
        second = "n" if correlated else "m"
        upper = "m==2" if correlated else "m>=1 && m<=2"
        (project / "src/main.w").write_text(f"""%%start
u8(u8,u8) walk=fn(n,m){{if(n>0){{walk(n-1,m)}}else{{if(m>0){{walk(n,m-1)}}else{{8}}}}}};
unit(u8,u8) inspect=fn(n,m){{u8 y=walk(n,{second});
    if(n>=1 && n<=2 && {upper}){{core.require(y!=8,{multi});}};
    if(n==3 && m==2){{core.require(y!=8,{later});}};
}};
%%end""")
        (project / "wosy.toml").write_text(manifest.format(output=target))
        r = subprocess.run([cli, "check", *scope, *quota], cwd=project, capture_output=True, timeout=30)
        expected = {(): b"R", ("--max-errors", "2"): b"RR", ("--all-errors",): b"RRL" if correlated else b"RRRRL"}[quota]
        assert (r.returncode, r.stdout, r.stderr) == (116, b"", expected), (target, correlated, scope, quota, r)
        out = project / ".wosy/outputs/check"
        assert (out / "later.json").is_file() == (b"L" in expected), r
        if b"L" in expected:
            assert json.loads((out / "later.json").read_text()) == {"type":{"kind":"u8"},"value":3}, r
        count += 1
print(f"{count} reports preserve one/two typed ranks, same-actual correlation and exact authored witnesses")
