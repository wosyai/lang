"""The same original joint order survives a selected closure in direct output position."""
from itertools import chain, product
from pathlib import Path
import json
import subprocess
import sys
import tempfile

cli=Path(sys.argv[1]).resolve(strict=True)
manifest=Path(__file__).with_name("exact-local-array-cells-quota.py").read_text().split('manifest = """',1)[1].split('"""',1)[0]
factory="i8(i8)(i8,i8) make=fn(n,m){i8(i8) read=fn(v){if(v==4){n}else{m}};read};"
failfile='{.stdout="";.stderr="SELECTED-TAIL";.code=106;.files=[{.path="actual.json";.state=y;}];}'
no='{.stdout="";.stderr="INALTERADA";.code=107;.files=[];}'
targets=("native","wasm-wasip1")
scopes=((),("--main-flow-only",),("--declared-package",))
quotas=((),("--max-errors","2"),("--all-errors",))
cases=chain(
    product(targets,("module","sibling","dependency"),(False,True),(False,True),("left","right"),scopes,quotas,("i8",)),
    product(targets,("module",),(False,True),(False,True),("left","right"),((),),((),("--all-errors",)),("i64",)),
)
count=0
for target,layout,active,bad,chosen,scope,quota,integer in cases:
    with tempfile.TemporaryDirectory(prefix="dev3-selected-scalar-") as d:
        p=Path(d); (p/"src").mkdir()
        config=manifest.format(output=target)
        definition=factory.replace("i8",integer)
        provider=definition
        if layout=="sibling":
            (p/"src/provider.w").write_text("%%start\n"+definition+"\n%%end")
            provider='lib=namespace app "provider.w";'
        elif layout=="dependency":
            dep=p/"other"; (dep/"src").mkdir(parents=True)
            (dep/"wosy.toml").write_text(config.replace('name = "app"','name = "other"'))
            (dep/"src/main.w").write_text("%%start\n"+definition+"\n%%end")
            config+='\n[dependencies.other]\npath="other"\n'
            provider='lib=namespace other "main.w";'
        name="make" if layout=="module" else "lib.make"
        op="!=" if bad else "=="
        args,selected,selector=("7,9","n",4) if chosen=="left" else ("9,7","m",0)
        start=f"outer({args});" if active else ""
        order="n<m" if chosen=="left" else "m<n"
        (p/"wosy.toml").write_text(config)
        (p/"src/main.w").write_text(f"""%%start
{provider}
i8(i8,i8) inspect=fn(n,m){{i8(i8) read={name}(n,m); read({selector})}};
unit(i8,i8) outer=fn(n,m){{if({order}){{i8 y=inspect(n,m); core.require(y=={selected},{no}); if({selected}==7){{core.require(y{op}7,{failfile});}};}};}};
{start}
%%end""".replace("i8",integer))
        r=subprocess.run([cli,"check",*scope,*quota],cwd=p,capture_output=True,timeout=20)
        rejected=bad and (active or scope!=("--main-flow-only",))
        expected=(106,b"",b"SELECTED-TAIL") if rejected else (0,b"",b"")
        assert (r.returncode,r.stdout,r.stderr)==expected,(target,layout,active,bad,chosen,scope,quota,r)
        state=p/".wosy/outputs/check/actual.json"
        assert state.is_file()==rejected,r
        if rejected:
            assert json.loads(state.read_text())=={"type":{"kind":integer},"value":7},r
        assert not list(p.rglob("artifact-manifest.json"))
        count+=1
print(f"{count} direct selected closure returns preserve the original signed order and selected parameter")
