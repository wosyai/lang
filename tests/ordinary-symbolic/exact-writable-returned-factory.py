"""Writable returned closure aliases share one original environment, not another."""
from itertools import product
from pathlib import Path
import json
import subprocess
import sys
import tempfile

cli=Path(sys.argv[1]).resolve(strict=True)
manifest=Path(__file__).with_name("exact-local-array-cells-quota.py").read_text().split('manifest = """',1)[1].split('"""',1)[0]
valid='{.stdout="";.stderr="STATE";.code=103;.files=[];}'
wrong='{.stdout="";.stderr="WRITABLE-ENVIRONMENT";.code=104;.files=[{.path="alias.json";.state=after;},{.path="sibling.json";.state=sibling;}];}'
factory="i8(i8)(i8) make=fn(n){i8(i8) replace=fn(v){i8 old=n; n=v; old};replace};"
count=0
for target,layout,active,fail,scope,quota in product(
    ("native","wasm-wasip1"),("module","sibling","dependency"),(False,True),(False,True),
    ((),("--main-flow-only",),("--declared-package",)),((),("--max-errors","2"),("--all-errors",)),
):
    with tempfile.TemporaryDirectory(prefix="dev3-writable-invocation-") as d:
        p=Path(d); (p/"src").mkdir()
        prefix=factory
        name="make"
        if layout=="sibling":
            (p/"src/provider.w").write_text("%%start\n"+factory+"\n%%end")
            prefix='lib=namespace app "provider.w";'
            name="lib.make"
        config=manifest.format(output=target)
        if layout=="dependency":
            lib=p/"provider"; (lib/"src").mkdir(parents=True)
            (lib/"wosy.toml").write_text(config.replace('name = "app"','name = "provider"'))
            (lib/"src/main.w").write_text("%%start\n"+factory+"\n%%end")
            config+='\n[dependencies.provider]\npath="provider"\n'
            prefix='lib=namespace provider "main.w";'
            name="lib.make"
        (p/"wosy.toml").write_text(config)
        start="inspect(4);" if active else ""
        op="!=" if fail else "=="
        (p/"src/main.w").write_text(f"""%%start
{prefix}
unit(i8) inspect=fn(origin){{
 i8(i8) first={name}(origin); i8(i8) alias=first; i8(i8) second={name}(3);
 i8 prior=first(7); i8 after=alias(9); i8 sibling=second(4);
 i8 current=first(2);
 core.require(prior==origin,{valid});
 core.require(after==7,{valid});
 core.require(sibling==3,{valid});
 core.require(current==9,{valid});
 if(origin==4){{core.require(after{op}7,{wrong});}};
}};
{start}
%%end""")
        r=subprocess.run([cli,"check",*scope,*quota],cwd=p,capture_output=True,timeout=20)
        rejected=fail and (active or scope!=("--main-flow-only",))
        expected=(104,b"",b"WRITABLE-ENVIRONMENT") if rejected else (0,b"",b"")
        assert (r.returncode,r.stdout,r.stderr)==expected,(target,layout,active,fail,scope,quota,r)
        for label,value in (("alias",7),("sibling",3)):
            state=p/f".wosy/outputs/check/{label}.json"
            assert state.is_file()==rejected
            if rejected:
                assert json.loads(state.read_text())=={"type":{"kind":"i8"},"value":value}
        assert not list(p.rglob("artifact-manifest.json"))
        count+=1
print(f"{count} local returned callable cases share only the correct mutable activation")
