"""Reached local fixed-array captures and capped ordinary paths share their live call histories."""
from itertools import product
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




def source(nested, refute, entry):
    dims="[2][2]" if nested else "[2]"
    initial="[[value,29],[49,7]]" if nested else "[value,7]"
    selection="copied[index][index]" if nested else "copied[index]"
    outer="49" if nested else "7"
    expected="7" if entry and nested else outer if entry else "3"
    test="!=" if refute else "=="
    return f"""%%start
unit(u64,i8) inspect=fn(index,value) {{
    core.narrow(value==1 || value==3, {{.stdout="";.stderr="INPUT";.code=60;.files=[];}});
    i8{dims} original={initial};
    i8{dims} copied=original;
    value=9;
    if(index<=1) {{
      i8 observed={selection};
      core.require(value==9, {{.stdout="";.stderr="WRONG-STATE";.code=58;.files=[];}});
      core.require(observed{test}{expected}, {{.stdout="";.stderr="ARRAY";.code=61;
          .files=[{{.path="state.json";.state=observed;}}];}});
    }};
}};
inspect({entry},3);
%%end""",int(expected)


with tempfile.TemporaryDirectory(prefix="dev3-lexical-array-history") as stage:
    count=0
    for target,nested,refute,entry,scope,quota in product(("native","wasm-wasip1"),
            (False,True),(False,True),(0,1),((),("--main-flow-only",),("--declared-package",)),
            ((),("--max-errors","2"),("--all-errors",))):
        root=Path(stage)/str(count)
        (root/"src").mkdir(parents=True)
        (root/"wosy.toml").write_text(manifest.format(output=target))
        program,selected=source(nested,refute,entry)
        (root/"src/main.w").write_text(program)
        actual=subprocess.run([cli,"check",*scope,*quota],cwd=root,capture_output=True,timeout=20)
        assert (actual.returncode,actual.stdout,actual.stderr)==(61 if refute else 0,b"",b"ARRAY" if refute else b""),(
            target,nested,refute,entry,scope,quota,actual)
        published=list(root.rglob("state.json"))
        assert len(published)==int(refute),published
        if refute:
            assert published[0].read_bytes()==f'{{"type":{{"kind":"i8"}},"value":{selected}}}\n'.encode()
        count+=1
print(f"{count} local fixed-array scenarios preserve typed selected receipts in bounded Check")
