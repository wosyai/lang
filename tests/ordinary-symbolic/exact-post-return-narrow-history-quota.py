"""A quota chooses source failures; it must not erase a prior executed branch."""
from itertools import product
from pathlib import Path
import subprocess
import sys
import tempfile

cli=Path(sys.argv[1]).resolve(strict=True)
manifest=Path(__file__).with_name("exact-local-array-cells-quota.py").read_text().split('manifest = """',1)[1].split('"""',1)[0]

def out(code,text):
    return '{.stdout="";.stderr="'+text+'";.code='+str(code)+';.files=[];}'

shapes={
    "single":("unit(i8) child=fn(mapped)","mapped","mapped==5"),
    "repeat":("unit(i8,i8) child=fn(tag,mapped)","mapped,mapped","mapped==5 && tag>=-128"),
    "mixed":("unit(i8,i8) child=fn(tag,mapped)","value,mapped","mapped==5 && tag>=-128"),
    "original":("unit(i8,i8) child=fn(tag,original)","5,value","original>=0 && tag==5"),
}
for target,family,entry,prefilter,scope,quota in product(
    ("native","wasm-wasip1"),shapes,("","inspect(1);","inspect(-1);"),(False,True),
    ((),("--main-flow-only",),("--declared-package",)),((),("--max-errors","2"),("--all-errors",)),
):
    signature,args,guard=shapes[family]
    reach_bad=entry=="inspect(-1);" or (not entry and not prefilter and scope!=("--main-flow-only",))
    expected=(81,b"",b"SOURCE") if reach_bad and prefilter else ((79,b"",b"PRUNE") if reach_bad else (0,b"",b""))
    with tempfile.TemporaryDirectory(prefix="dev3-post-return-narrow-") as t:
        root=Path(t);(root/"src").mkdir()
        (root/"wosy.toml").write_text(manifest.format(output=target))
        (root/"src/main.w").write_text(f"""%%start
            i8(i8) route=fn(value) {{if(value>=0){{5}}else{{7}}}};
            {signature} {{core.narrow({guard},{out(79,"PRUNE")});}};
            unit(i8) inspect=fn(value) {{
                {f'core.narrow(value>=0,{out(81,"SOURCE")});' if prefilter else ''}
                i8 mapped=route(value);
                child({args});
                core.require(mapped==5,{out(80,"RESULT")});
            }};
            {entry}
        %%end""")
        result=subprocess.run([cli,"check",*scope,*quota],cwd=root,capture_output=True,timeout=20)
        assert (result.returncode,result.stdout,result.stderr)==expected,(target,family,entry,prefilter,scope,quota,result)
print("432 exact Check quota cases retain the same authored branches through typed return and Narrow")
