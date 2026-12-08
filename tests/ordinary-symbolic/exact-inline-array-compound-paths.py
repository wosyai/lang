"""Returned local cells participate in authored checks without a scalar alias."""
from itertools import product
import subprocess
import sys
import tempfile
from pathlib import Path

cli=Path(sys.argv[1]).resolve(strict=True)
manifest=Path(__file__).with_name("exact-local-array-cells-quota.py").read_text().split('manifest = """',1)[1].split('"""',1)[0]
output=lambda code,text:'{.stdout="";.stderr="%s";.code=%d;.files=[];}'%(text,code)
positive=output(87,"UNREACHED")
accepted=output(86,"ACCEPTED")
narrow=output(84,"ARRAY-NARROW")
refuted=output(85,"ARRAY-COMPOUND")
count=0
for target,context,fail,scope,quota in product(
    ("native","wasm-wasip1"),("unused","accepted","contradicts-narrow"),(False,True),
    ((),("--main-flow-only",),("--declared-package",)),((),("--max-errors","2"),("--all-errors",)),
):
    root_call={"unused":"","accepted":"audit(7);","contradicts-narrow":"audit(0);"}[context]
    required="8" if fail else "9"
    with tempfile.TemporaryDirectory(prefix="dev3-array-compound-") as folder:
        p=Path(folder)
        (p/"src").mkdir()
        (p/"wosy.toml").write_text(manifest.format(output=target))
        (p/"src/main.w").write_text(f"""%%start
i8[2](i8) produce=fn(n){{[n,9]}};
unit(i8) audit=fn(n){{
    i8[2] result=produce(n);
    core.narrow(result[0]>0,{narrow});
    if(result[0]<1 && result[1]==9){{core.require(false,{positive});}};
    core.require(n>0,{accepted});
    core.require(result[0]==n && !(result[1]<9) && result[1]=={required},{refuted});
}};
{root_call}
%%end""")
        r=subprocess.run([cli,"check",*scope,*quota],cwd=p,capture_output=True,timeout=20)
        if context=="contradicts-narrow":
            expected=(84,b"",b"ARRAY-NARROW")
        elif fail and (context!="unused" or scope!=("--main-flow-only",)):
            expected=(85,b"",b"ARRAY-COMPOUND")
        else:
            expected=(0,b"",b"")
        assert (r.returncode,r.stdout,r.stderr)==expected,(target,context,fail,scope,quota,r)
        assert not list(p.rglob("artifact-manifest.json"))
        count+=1
print(f"{count} array conditions respect ordinary Narrow and short-circuit order")
