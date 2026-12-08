"""A returned readonly descriptor retains the original factory activation."""
from itertools import product
from pathlib import Path
import json
import subprocess
import sys
import tempfile

cli=Path(sys.argv[1]).resolve(strict=True)
manifest=Path(__file__).with_name("exact-local-array-cells-quota.py").read_text().split('manifest = """',1)[1].split('"""',1)[0]
first='{.stdout="";.stderr="FIRST-ACTIVATION";.code=93;.files=[];}'
witness='{.stdout="";.stderr="FACTORY-ACTIVATION";.code=94;.files=[{.path="value.json";.state=z;}];}'
count=0
for target,layout,reached,copied,fail,scope,quota in product(
    ("native","wasm-wasip1"),("module","sibling","dependency"),(False,True),(False,True),(False,True),
    ((),("--main-flow-only",),("--declared-package",)),((),("--max-errors","2"),("--all-errors",)),
):
    start="audit(7);" if reached else ""
    select="i8(i8) alias=second; i8 z=alias(4);" if copied else "i8 z=second(4);"
    op="!=" if fail else "=="
    with tempfile.TemporaryDirectory(prefix="dev3-factory-activation-") as d:
        p=Path(d); (p/"src").mkdir()
        config=manifest.format(output=target)
        factory="i8(i8)(i8) make=fn(n){i8(i8) read=fn(v){if(v==4){n}else{v}};read};"
        if layout=="sibling":
            (p/"src/factory.w").write_text("%%start\n"+factory+"\n%%end")
            factory='data=namespace app "factory.w";'
        elif layout=="dependency":
            lib=p/"provider"; (lib/"src").mkdir(parents=True)
            (lib/"wosy.toml").write_text(config.replace('name = "app"','name = "provider"'))
            (lib/"src/main.w").write_text('%%start\n'+factory+'\nunit() unused=fn{core.require(false,{.stdout="";.stderr="UNREACHED DEPENDENCY";.code=77;.files=[];});};\n%%end')
            config+='\n[dependencies.provider]\npath="provider"\n'
            factory='data=namespace provider "main.w";'
        (p/"wosy.toml").write_text(config)
        select_factory="data.make" if layout!="module" else "make"
        (p/"src/main.w").write_text(f"""%%start
{factory}
unit(i8) audit=fn(n){{
    i8(i8) first={select_factory}(3);
    i8(i8) second={select_factory}(n);
    i8 a=first(4);
    {select}
    core.require(a==3,{first});
    core.require(z==n,{first});
    if(n==7){{core.require(z{op}7,{witness});}};
}};
{start}
%%end""")
        r=subprocess.run([cli,"check",*scope,*quota],cwd=p,capture_output=True,timeout=20)
        rejected=fail and (reached or scope!=("--main-flow-only",))
        expected=(94,b"",b"FACTORY-ACTIVATION") if rejected else (0,b"",b"")
        assert (r.returncode,r.stdout,r.stderr)==expected,(target,layout,reached,copied,fail,scope,quota,r)
        state=p/".wosy/outputs/check/value.json"
        assert state.is_file()==rejected,r
        if rejected:
            assert json.loads(state.read_text())=={"type":{"kind":"i8"},"value":7},r
        assert not list(p.rglob("artifact-manifest.json"))
        count+=1
print(f"{count} readonly local factory results keep original capture across separate activations")
