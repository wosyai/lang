"""Run an actual bound integer child under ordinary publication quotas."""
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
  i8() child = fn {{ core.{directive}({predicate}, {report}); 7 }};
  unit() startup = fn {{
      i8 saved = child();
      core.require(saved != 7, {caller});
  }};
  startup();
  %%end
"""
with tempfile.TemporaryDirectory(prefix="dev3-bound-integer-") as work:
    root=Path(work)
    (root/"src").mkdir()
    for target in ("native","wasm-wasip1"):
      (root/"wosy.toml").write_text(manifest.format(output=target))
      for directive,predicate in (("require","false"),("narrow","false"),("narrow","true")):
        body=program.format(directive=directive,predicate=predicate,report=report(234,"CHILD"),
                            caller=report(235,"CALLER"))
        (root/"src/main.w").write_text(body)
        for scope in ("--main-flow-only","--declared-package"):
          for quota in ((),("--all-errors",)):
            process=subprocess.run([cli,"check",scope,*quota],cwd=root,capture_output=True,timeout=15)
            expected=(235,b"CALLER") if predicate == "true" else (
                234,b"CHILDCALLER" if directive == "require" and quota else b"CHILD")
            print(target,directive,predicate,scope,quota,(process.returncode,process.stderr)==expected and not process.stdout,
                  process.returncode,process.stderr,flush=True)
            assert (process.returncode,process.stderr)==expected and not process.stdout, process
            assert {str(path.relative_to(root)) for path in root.rglob("*")} == {"src","src/main.w","wosy.toml"}
