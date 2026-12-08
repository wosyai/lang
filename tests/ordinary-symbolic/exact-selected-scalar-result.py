"""A scalar returned by a selected ordinary closure preserves the caller facts."""
from itertools import product
from pathlib import Path
import json
import subprocess
import sys
import tempfile

cli=Path(sys.argv[1]).resolve(strict=True)
manifest=Path(__file__).with_name("exact-local-array-cells-quota.py").read_text().split('manifest = """',1)[1].split('"""',1)[0]
factory="i8(i8)(i8) make=fn(n){i8(i8) read=fn(v){if(v==4){n}else{v}};read};"
failfile='{.stdout="";.stderr="SELECTED-SCALAR";.code=106;.files=[{.path="actual.json";.state=y;}];}'
no='{.stdout="";.stderr="INALTERADA";.code=107;.files=[];}'
count=0
for target,layout,active,bad,scope,quota in product(
    ("native","wasm-wasip1"),("module","sibling","dependency"),(False,True),(False,True),
    ((),("--main-flow-only",),("--declared-package",)),((),("--max-errors","2"),("--all-errors",)),
):
    with tempfile.TemporaryDirectory(prefix="dev3-selected-scalar-") as d:
        p=Path(d); (p/"src").mkdir()
        config=manifest.format(output=target)
        provider=factory
        if layout=="sibling":
            (p/"src/provider.w").write_text("%%start\n"+factory+"\n%%end")
            provider='lib=namespace app "provider.w";'
        elif layout=="dependency":
            dep=p/"other"; (dep/"src").mkdir(parents=True)
            (dep/"wosy.toml").write_text(config.replace('name = "app"','name = "other"'))
            (dep/"src/main.w").write_text("%%start\n"+factory+"\n%%end")
            config+='\n[dependencies.other]\npath="other"\n'
            provider='lib=namespace other "main.w";'
        name="make" if layout=="module" else "lib.make"
        op="!=" if bad else "=="
        start="outer(7);" if active else ""
        (p/"wosy.toml").write_text(config)
        (p/"src/main.w").write_text(f"""%%start
{provider}
i8(i8) inspect=fn(n){{i8(i8) read={name}(n); i8 result=read(4); result}};
unit(i8) outer=fn(n){{i8 y=inspect(n); core.require(y==n,{no}); if(n==7){{core.require(y{op}7,{failfile});}};}};
{start}
%%end""")
        r=subprocess.run([cli,"check",*scope,*quota],cwd=p,capture_output=True,timeout=20)
        rejected=bad and (active or scope!=("--main-flow-only",))
        expected=(106,b"",b"SELECTED-SCALAR") if rejected else (0,b"",b"")
        assert (r.returncode,r.stdout,r.stderr)==expected,(target,layout,active,bad,scope,quota,r)
        state=p/".wosy/outputs/check/actual.json"
        assert state.is_file()==rejected,r
        if rejected:
            assert json.loads(state.read_text())=={"type":{"kind":"i8"},"value":7},r
        assert not list(p.rglob("artifact-manifest.json"))
        count+=1
print(f"{count} selected callable scalar returns under original lexical and dependency scopes")
