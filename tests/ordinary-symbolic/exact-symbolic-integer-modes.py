"""Broad arithmetic preimages retain exact typed values and lexical aliases."""
from itertools import product
import json
from pathlib import Path
import subprocess
import sys
import tempfile
cli=Path(sys.argv[1]).resolve(strict=True)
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


count = 0
for (kind,bits,signed), target, operation, bad, quota, terminal in product(
    (("i64",64,True),("u64",64,False),("i128",128,True),("u128",128,False)),
    ("native","wasm-wasip1"), ("saturating-add","saturating-subtract","wrapping-add","wrapping-subtract","reflected-wrapping"),
    (False,True), ((),("--max-errors","2"),("--all-errors",)), (False,True),
):
    minimum = -(1<<(bits-1)) if signed else 0
    maximum = (1<<(bits-int(signed)))-1
    if operation=="saturating-add":
        expression, extreme, expected, rest = "input +| 1", maximum, maximum, "output > alias"
    elif operation=="saturating-subtract":
        expression, extreme, expected, rest = "input -| 1", minimum, minimum, "output < alias"
    elif operation=="wrapping-add":
        expression, extreme, expected, rest = "input +@ 1", maximum, minimum, "output > alias"
    elif operation=="wrapping-subtract":
        expression, extreme, expected, rest = "input -@ 1", minimum, maximum, "output < alias"
    else:
        expression, extreme, expected = "0 -@ input", minimum, minimum
        rest = f"output > {minimum}" if signed else "output > 0"
    with tempfile.TemporaryDirectory(prefix="dev3-symbolic-machine-affine-") as temp:
        root = Path(temp)
        (root/"src").mkdir()
        (root/"wosy.toml").write_text(manifest.format(output=target))
        relation = "!=" if bad else "=="
        end = "" if terminal else ";"
        (root/"src/main.w").write_text(f"""%%start
unit({kind}) inspect = fn(input) {{
    {kind} alias = input;
    {kind} output = {expression};
    if (input == {extreme}) {{
        core.require(output {relation} {expected}, {{
            .stdout="";.stderr="BOUNDARY";.code=111;
            .files=[{{.path="input.json";.state=alias;}},{{.path="output.json";.state=output;}}];
        }});
    }} else {{
        core.require({rest}, {{.stdout="";.stderr="INTERIOR";.code=112;.files=[];}});
    }}{end}
}};
%%end""")
        proc=subprocess.run([cli,"check",*quota],cwd=root,capture_output=True,timeout=20)
        want = (111,b"",b"BOUNDARY") if bad else (0,b"",b"")
        assert (proc.returncode,proc.stdout,proc.stderr)==want,(kind,target,operation,bad,quota,terminal,proc)
        for name, value in (("input",extreme),("output",expected)):
            path = root/".wosy/outputs/check"/(name+".json")
            assert path.is_file()==bad
            if bad:
                witness=json.loads(path.read_text())
                assert witness["type"]=={"kind":kind} and int(witness["value"])==value,witness
        assert not list(root.rglob("artifact-manifest.json"))
        count+=1
print(f"{count} exact wide arithmetic preimages and aliases")
