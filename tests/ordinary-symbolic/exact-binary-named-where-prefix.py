"""Verified recursive summaries apply to the exact typed suffix inside their where clause."""
from itertools import product
import json
from pathlib import Path
import subprocess
import sys
import tempfile
cli = Path(sys.argv[1]).resolve(strict=True)
manifest = """[package]
name = "app"
default_target = "app"
source_root = "src"
[comments]
categories = []
[builders]
[runners]
[targets.app]
root = "src/main.w"
[targets.app.artifacts.main]
artifact = "RuntimeStdio"
[targets.app.artifacts.main.profiles.dev]
backend = "llvm"
output = "{output}"
builder = "never"
run_runner = "never"
[targets.app.profiles.dev]
main_artifact = "main"
"""
prefixes=(("proved",4,2,7),("ordinary", -1,0,9),("suffix-up",-1,3,7),("suffix-after-several",8,2,7))
count=0
for target, (name,page,slot,expected), (fail,theorem), depth, scope, limit in product(
    ("native","wasm-wasip1"), prefixes, ((False,"proved"),(True,"proved"),(False,"refuted"),(False,"empty")),(0,1,2),
    ((),("--main-flow-only",),("--declared-package",)),((),("--max-errors","2"),("--all-errors",)),
):
    theorem_result=7 if theorem=="proved" else 8
    minimum=5 if theorem=="empty" else 0
    wrapper="unit(i8,u8) relay=fn(p,s){inspect(p,s);};" if depth==2 else ""
    call="relay" if depth==2 else "inspect"
    rule=("!=" if fail else "==")
    program=f'''%%start
u8(i8,u8) descend=fn(page,slot){{
    if(page<0) {{ if(slot>1) {{descend(0,slot-2)}} else {{9}} }}
    else {{
        if(page>0) {{if(slot<3) {{descend(page-1,slot+1)}} else {{descend(page-1,0)}}}}
        else {{if(slot>1) {{descend(0,slot-2)}} else {{7}}}}
    }}
}};
proof rank for descend(p,s) -> (out)
where (p >= {minimum} && p <= 4 && s <= 3) ensures (out == {theorem_result}) decreases (p,s) {{
    if(p<0) {{if(s>1) {{core.use(rank(0,s-2));}}else{{core.show(out=={theorem_result});}}}}
    else {{
        if(p>0) {{if(s<3){{core.use(rank(p-1,s+1));}}else{{core.use(rank(p-1,0));}}}}
        else {{if(s>1) {{core.use(rank(0,s-2));}}else{{core.show(out=={theorem_result});}}}}
    }}
}}
unit(i8,u8) inspect=fn(p,s){{
    u8 returned=descend(p,s);
    core.require(returned {rule} {expected},{{.stdout="";.stderr="ORIGINAL";.code=116;
        .files=[{{.path="returned.json";.state=returned;}}];}});
}};
{wrapper}
{call}({page},{slot});
%%end'''
    if depth==0:
        declarations, consumer=program.split("unit(i8,u8) inspect=fn(p,s){",1)
        direct=consumer.split("\n};\n",1)[0].replace("descend(p,s)",f"descend({page},{slot})")
        program=declarations+direct.lstrip()+"\n%%end"
    with tempfile.TemporaryDirectory(prefix="dev3-named-where-prefix-") as temp:
        root=Path(temp)
        (root/"src").mkdir()
        (root/"src/main.w").write_text(program)
        (root/"wosy.toml").write_text(manifest.format(output=target))
        parsed=subprocess.run([cli,"parse"],cwd=root,capture_output=True,timeout=8)
        assert parsed.returncode==0,(name,parsed.stderr)
        observed=subprocess.run([cli,"check",*scope,*limit],cwd=root,capture_output=True,timeout=20)
        if theorem=="refuted" and name!="ordinary":
            assert (observed.returncode,observed.stdout)==(1,b""),(target,name,depth,scope,limit,observed)
            assert b"proof obligation failed" in observed.stderr and b"out == 8" in observed.stderr,observed
            if name=="suffix-up":
                assert b"descend(0,slot-2)" in observed.stderr,observed
        else:
            expected_process=(116,b"",b"ORIGINAL") if fail else (0,b"",b"")
            assert (observed.returncode,observed.stdout,observed.stderr)==expected_process,(target,name,fail,theorem,depth,scope,limit,observed)
        witness=root/".wosy/outputs/check/returned.json"
        assert witness.is_file()==fail
        if fail: assert json.loads(witness.read_text())=={"type":{"kind":"u8"},"value":expected}
        assert not list(root.rglob("artifact-manifest.json"))
        count+=1
print(f"{count} exact call entries distinguish the ordinary outside result and the first applicable proof suffix")
