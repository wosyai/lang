"""Aliases keep the chosen activation alive after its declaring block exits."""
from itertools import chain, product
from pathlib import Path
import json
import subprocess
import sys
import tempfile

cli=Path(sys.argv[1]).resolve(strict=True)
manifest=Path(__file__).with_name("exact-local-array-cells-quota.py").read_text().split('manifest = """',1)[1].split('"""',1)[0]
no='{.stdout="";.stderr="CAPTURE-LIFETIME";.code=108;.files=[];}'
reported='{.stdout="";.stderr="PROMOTED-ALIAS";.code=109;.files=[{.path="selected.json";.state=b;}];}'
scopes=((),("--main-flow-only",),("--declared-package",))
quotas=((),("--max-errors","2"),("--all-errors",))
targets=("native","wasm-wasip1")
launches=("dormant","then","else")
cases=chain(
    product(targets,("module","sibling","dependency"),(False,True),launches,(False,True),scopes,quotas,(False,)),
    product(targets,("module",),(False,True),launches,(False,),scopes,quotas,(True,)),
)
count=0
for target,layout,mutable,launch,bad,scope,quota,both_arms in cases:
    with tempfile.TemporaryDirectory(prefix="dev3-promoted-factory-") as d:
        p=Path(d); (p/"src").mkdir()
        expression="i8 old=n; n=v; old" if mutable else "if(v==2){v}else{n}"
        factory=f"i8(i8)(i8) make=fn(n){{i8(i8) retained=fn(v){{{expression}}};retained}};"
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
        start={"dormant":"","then":"inspect(7,5);","else":"inspect(0,5);"}[launch]
        new_a="4" if mutable else "seed"
        new_b="7" if mutable else "seed"
        old_a=("4" if mutable else "11") if both_arms else "3"
        old_b="7" if mutable else ("11" if both_arms else "3")
        alternate=f"""else{{
     i8(i8) other={name}(11);
     left=other; right=other;
     i8 observed=other(4); core.require(observed==11,{no});
 }}""" if both_arms else ""
        op="!=" if bad else "=="
        (p/"wosy.toml").write_text(config)
        (p/"src/main.w").write_text(f"""%%start
{provider}
unit(i8,i8) inspect=fn(flag,seed){{
 i8(i8) left={name}(3); i8(i8) right=left;
 i8(i8) independent={name}(seed);
 if(flag==7){{
     i8(i8) inner={name}(seed);
     left=inner; right=inner;
     i8 seen=inner(4); core.require(seen==seed,{no});
 }}{alternate};
 i8 a=left(7); i8 b=right(9); i8 same=independent(8);
 core.require(same==seed,{no});
 if(flag==7){{
     core.require(a=={new_a},{no});
     core.require(b=={new_b},{no});
     if(seed==5){{core.require(b{op}{new_b},{reported});}};
 }}else{{
     core.require(a=={old_a},{no});
     core.require(b=={old_b},{no});
 }};
}};
{start}
%%end""")
        r=subprocess.run([cli,"check",*scope,*quota],cwd=p,capture_output=True,timeout=20)
        rejected=bad and (launch=="then" or (launch=="dormant" and scope!=("--main-flow-only",)))
        expected=(109,b"",b"PROMOTED-ALIAS") if rejected else (0,b"",b"")
        assert (r.returncode,r.stdout,r.stderr)==expected,(target,layout,mutable,launch,bad,scope,quota,r)
        state=p/".wosy/outputs/check/selected.json"
        assert state.is_file()==rejected,r
        if rejected:
            assert json.loads(state.read_text())=={"type":{"kind":"i8"},"value":(7 if mutable else 5)},r
        assert not list(p.rglob("artifact-manifest.json"))
        count+=1
print(f"{count} selected activation alias checks past lexical block exit")
