"""Ordinary fixed-array cells have independent facts and retain snapshots at reads."""
from itertools import product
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


def require(condition, label, code, selected=None):
    files = "[]" if selected is None else '[{.path="observed.json";.state='+selected+';}]'
    return 'core.require('+condition+', {.stdout="";.stderr="'+label+'";.code='+str(code)+';.files='+files+';});'


def fixture(case):
    if case == "unwritten-stability":
        return ("i8[2] table; i8 prior=table[0]; i8 later=table[0];"
            + require("prior==later","STABILITY",65), 0, b"", None)
    if case == "independent-cells":
        return ("i8[2] table; table[0]=3; i8 value=table[1];"
            +require("value==3","UNWRITTEN",66,"value"), 66,b"UNWRITTEN",
            b'{"type":{"kind":"i8"},"value":{"kind":"alternatives","values":'
            b'[{"kind":"range","minimum":-128,"maximum":2},{"kind":"range","minimum":4,"maximum":127}]}}\n')
    if case == "written-cell":
        return ("i8[2] table; table[0]=3; i8 value=table[0];"
            +require("value==3","WRITTEN",67), 0,b"",None)
    if case == "preserve-old-and-sibling":
        return ("i8[2] table=[3,7]; i8 prior=table[0]; table[0]=5;"
            "i8 later=table[0]; i8 sibling=table[1];"
            +require("prior==3","OLD",68)+require("later==5","CURRENT",69)
            +require("sibling==7","SIBLING",70), 0,b"",None)
    if case == "local-source-write":
        return ("i8[2] table=[3,7]; i8 prior=table[0];i8 assigned=5;"
            "table[0]=assigned;i8 value=table[0];"
            +require("prior==3","BEFORE",72)+require("value==5","AFTER",73), 0,b"",None)
    if case == "large-sparse":
        return ("i8[100000] table;table[99999]=3;i8 value=table[99999];"
            +require("value==3","SPARSE",74), 0,b"",None)
    if case == "conditional-write":
        return ("i8[2] table=[3,7];i8 prior=table[0];if(prior==3){table[0]=9;};i8 value=table[0];"
            +require("value==9","CONDITIONAL",75), 0,b"",None)
    if case.startswith("same-extent"):
        initializer="=[3,7]" if case=="same-extent-fixed" else ""
        return ("i8[2] table"+initializer+";u64 extent=core.array_len(&table);"
            "table[1]=5;i8 selected=table[1];"
            +require("extent==2","EXTENT",76)+require("selected==5","ELEMENT",77),0,b"",None)
    if case=="independent-array-identities":
        return ("i8[2] left;i8[2] right;left[0]=3;right[0]=5;i8 first=left[0];i8 second=right[0];"
            +require("first==3","FIRST",78)+require("second==5","SECOND",79),0,b"",None)
    return ("i8[2] table=[3,7]; table[0]=5; i8 value=table[0];"
        +require("value==3","NEW",71,"value"), 71,b"NEW",b'{"type":{"kind":"i8"},"value":5}\n')


for target, case, run, scope, quota in product(
    ("native", "wasm-wasip1"),
    ("unwritten-stability", "independent-cells", "written-cell", "preserve-old-and-sibling", "refuted-overwrite",
     "local-source-write", "large-sparse", "conditional-write", "same-extent-fixed",
     "same-extent-runtime", "independent-array-identities"),
    ("", "inspect();"), ((),("--main-flow-only",),("--declared-package",)),
    ((), ("--max-errors", "2"), ("--all-errors",)),
):
    body, code, message, witness = fixture(case)
    with tempfile.TemporaryDirectory(prefix="dev3-array-cells-") as temporary:
        root = Path(temporary)
        (root/"src").mkdir()
        (root/"src/main.w").write_text("%%start\nunit() inspect=fn{"+body+"};"+run+"\n%%end\n")
        (root/"wosy.toml").write_text(manifest.format(output=target))
        got = subprocess.run([cli,"check",*scope,*quota],cwd=root,capture_output=True,timeout=20)
        if scope==("--main-flow-only",) and not run:
            code,message,witness=0,b"",None
        assert (got.returncode,got.stdout,got.stderr)==(code,b"",message), (target,case,run,scope,quota,got)
        files=list(root.rglob("observed.json"))
        assert len(files)==int(witness is not None), (target,case,run,quota,files)
        if witness is not None:
            assert files[0].read_bytes()==witness, (target,case,run,quota,files[0].read_bytes())


print("396 ordinary-array Check cases track extent, identity, writes and exact read witnesses")
