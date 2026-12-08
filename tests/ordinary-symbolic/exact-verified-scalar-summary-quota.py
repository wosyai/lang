"""A checked scalar summary has the same verdict under every output quota."""
from itertools import product
import json
from pathlib import Path
import subprocess
import sys
import tempfile

cli = Path(sys.argv[1]).resolve(strict=True)
manifest = """
[package]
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


def receipt(code, text, state=None):
    files = f'{{.path="{state}.json";.state=returned;}}' if state else ""
    return f'{{.stdout="";.stderr="{text}";.code={code};.files=[{files}];}}'

cut=receipt(226,"OUTSIDE")
observed=receipt(227,"SUMMARY","first")
second=receipt(228,"SECOND","second")
with tempfile.TemporaryDirectory(prefix="dev3-verified-scalar-quota") as stage:
    n=0
    for target,shape,refute,multiple in product(("native","wasm-wasip1"),("alias","reflect","unary-alias","unary-shift","unary-reflect"),(False,True),(False,True)):
        root=Path(stage)/str(n)
        (root/"src").mkdir(parents=True)
        (root/"wosy.toml").write_text(manifest.format(output=target))
        unary=shape.startswith("unary-")
        mode=shape.removeprefix("unary-")
        transform={"alias":"arg","reflect":"-1-arg","shift":"arg+1"}[mode]
        result={"alias":12,"reflect":-13,"shift":13}[mode]
        second_result={"alias":14,"reflect":-15,"shift":15}[mode]
        goal=transform.replace("arg","core.old(before)")
        if unary:
            calc=f"i16(i16) producer=fn(arg) {{i16 image={transform};image}};"
            spec=f"""proof canonical for producer(before)->(out)
where(before>=10 && before<=15) ensures(out=={goal}) {{}} """
            formals="value"
            signature="i16"
            narrowing=f"core.narrow(value>=10,{cut});core.narrow(value<=15,{cut});"
        else:
            calc=f"i16(i16,i16) inner=fn(tag,arg) {{if(tag<0){{}};{transform}}};"
            spec=f"""i16(i16,i16) producer=fn(tag,arg) {{i16 image=inner(tag,arg);image}};
proof canonical for producer(selector,before)->(out)
where(selector>=0 && before>=10) ensures(out=={goal}) {{}} """
            formals="tag,value"
            signature="i16,i16"
            narrowing=f"core.narrow(tag>=0,{cut});core.narrow(value>=10,{cut});"
        relation="!=" if refute else "=="
        more=f"if(value==14){{core.require(returned!={second_result},{second});}};" if multiple else ""
        checks=f"""unit({signature}) consumer=fn({formals}) {{
{narrowing}
i16 returned=producer({formals});
if(value==12){{core.require(returned{relation}{result},{observed});}};
{more}
}};"""
        (root/"src/main.w").write_text("%%start\n"+calc+spec+checks+"\n%%end")
        for scope,quota in product(((),("--main-flow-only",),("--declared-package",)),((),("--max-errors","2"),("--all-errors",))):
            in_scope = scope != ("--main-flow-only",)
            records = []
            if in_scope and refute: records.append((227,b"SUMMARY","first",result))
            if in_scope and multiple and (not records or quota): records.append((228,b"SECOND","second",second_result))
            expected=(records[0][0] if records else 0,b"",b"".join(record[1] for record in records))
            actual=subprocess.run([cli,"check",*scope,*quota],cwd=root,capture_output=True,timeout=20)
            assert (actual.returncode,actual.stdout,actual.stderr)==expected,(target,shape,refute,multiple,scope,quota,actual)
            output=root/".wosy/outputs/check"
            states={file.stem: json.loads(file.read_text()) for file in output.glob("*.json")}
            assert states=={name: {"type":{"kind":"i16"},"value":number} for _,_,name,number in records},states
            for file in output.glob("*.json"): file.unlink()
            n+=1
print(f"{n} typed scalar summary contracts agree across scope and quota")
