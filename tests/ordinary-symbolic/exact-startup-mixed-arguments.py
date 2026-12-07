"""A lexical Boolean must travel with an integer argument on the actual startup row."""
from pathlib import Path
import subprocess
import sys
import tempfile

cli=Path(sys.argv[1]).resolve()
manifest='''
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
'''
def report(code,label):
    return '{ .stdout = ""; .stderr = "'+label+'"; .code = '+str(code)+'; .files = []; }'


program = """%%start
 i8(bool,i8) choose = fn(flag,entry) { if(flag) { entry } else {5} };
 i8(i8) forward = fn(entry) {
    bool selected = FLAG;
    ACTION
 };
 i8 saved = forward(8);
 core.require(saved != VALUE, REPORT);
 %%end
"""
with tempfile.TemporaryDirectory(prefix="dev3-mixed-scalar-") as work:
    root=Path(work)
    (root/"src").mkdir()
    for target in ("native","wasm-wasip1"):
      (root/"wosy.toml").write_text(manifest.format(output=target))
      for flagged, value, rejected in (("true","8",True),("false","5",True),
                                      ("true","5",False),("false","8",False)):
        for kind, body in (
            ("bound","i8 observed = choose(selected,entry); observed"),
            ("tail","choose(selected,entry)"),
        ):
          source=program.replace("FLAG",flagged).replace("ACTION",body)
          source=source.replace("VALUE",value).replace("REPORT",report(237,"MIXED-LEXICAL"))
          (root/"src/main.w").write_text(source)
          for scope in ("--main-flow-only","--declared-package"):
            for quota in ((),("--all-errors",)):
                result=subprocess.run([cli,"check",scope,*quota],cwd=root,capture_output=True,timeout=15)
                expected = (237,b"MIXED-LEXICAL",b"") if rejected else (0,b"",b"")
                valid=(result.returncode,result.stderr,result.stdout)==expected
                print(target,flagged,kind,scope,quota,valid,result.returncode,result.stderr,flush=True)
                assert valid, result
                assert {str(item.relative_to(root)) for item in root.rglob("*")} == {"src","src/main.w","wosy.toml"}
