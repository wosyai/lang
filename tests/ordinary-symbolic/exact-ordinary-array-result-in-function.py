"""A returned fixed array retains symbolic links to the activation's input."""
from itertools import product
import json
from pathlib import Path
import subprocess
import sys
import tempfile

cli=Path(sys.argv[1]).resolve(strict=True)
manifest=Path(__file__).with_name("exact-local-array-cells-quota.py").read_text().split('manifest = """',1)[1].split('"""',1)[0]
ok='{.stdout="";.stderr="ARRAY-RELATION";.code=79;.files=[];}'
bad='{.stdout="";.stderr="ARRAY-RETURN";.code=80;.files=[{.path="cell.json";.state=b;}];}'
count=0
for target,called,branch,fail,scope,quota in product(
    ("native","wasm-wasip1"),(False,True),(False,True),(False,True),
    ((),("--main-flow-only",),("--declared-package",)),((),("--max-errors","2"),("--all-errors",)),
):
    p="if(n==7){[n,9]}else{[n,10]}" if branch else "[n,9]"
    start="audit(7);" if called else ""
    op="!=" if fail else "=="
    with tempfile.TemporaryDirectory(prefix="dev3-local-array-return-") as directory:
        root=Path(directory)
        (root/"src").mkdir()
        (root/"wosy.toml").write_text(manifest.format(output=target))
        (root/"src/main.w").write_text(f"""%%start
i8[2](i8) value=fn(n){{{p}}};
unit(i8) audit=fn(n){{
    i8[2] result=value(n);
    i8 a=result[0]; i8 b=result[1];
    core.require(a==n,{ok});
    if(n==7){{core.require(b{op}9,{bad});}};
}};
{start}
%%end""")
        r=subprocess.run([cli,"check",*scope,*quota],cwd=root,capture_output=True,timeout=20)
        reported=fail and (called or scope!=("--main-flow-only",))
        expected=(80,b"",b"ARRAY-RETURN") if reported else (0,b"",b"")
        assert (r.returncode,r.stdout,r.stderr)==expected,(target,called,branch,fail,scope,quota,r)
        file=root/".wosy/outputs/check/cell.json"
        assert file.is_file()==reported,r
        if reported:
            assert json.loads(file.read_text())=={"type":{"kind":"i8"},"value":9},r
        assert not list(root.rglob("artifact-manifest.json"))
        count+=1
print(f"{count} fixed array returns in functions retain exact argument relation")

# Preserve a baseline that exposes both branch facts without relying on
# unreachable or omitted branches. This also makes two concrete invocations
# of one provider observable through different same-frame result bindings.
for target,scope,quota in product(
    ("native","wasm-wasip1"),
    ((),("--main-flow-only",),("--declared-package",)),
    ((),("--max-errors","2"),("--all-errors",)),
):
    with tempfile.TemporaryDirectory(prefix="dev3-local-array-return-two-calls-") as directory:
        root=Path(directory)
        (root/"src").mkdir()
        (root/"wosy.toml").write_text(manifest.format(output=target))
        (root/"src/main.w").write_text(f"""%%start
i8[2](i8) value=fn(n){{if(n==7){{[n,9]}}else{{[n,10]}}}};
unit(i8) audit=fn(n){{
    i8[2] first=value(n);
    i8[2] second=value(8);
    i8 a=first[0]; i8 b=first[1];
    i8 c=second[0]; i8 d=second[1];
    core.require(a==n,{ok});
    core.require(c==8,{ok});
    core.require(d==10,{ok});
    if(n==7){{core.require(b==9,{ok});}};
    if(n!=7){{core.require(b==10,{ok});}};
}};
audit(7);
%%end""")
        r=subprocess.run([cli,"check",*scope,*quota],cwd=root,capture_output=True,timeout=20)
        assert (r.returncode,r.stdout,r.stderr)==(0,b"",b""),(target,scope,quota,r)
        assert not list(root.rglob("artifact-manifest.json"))
        count+=1
print(f"{count} fixed array return checks include distinct invocations")
