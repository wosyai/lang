"""Observe authored receipts through the actually selected integer tail edge."""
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
def state_report(code, label, selected):
    return ('{ .stdout = ""; .stderr = "'+label+'"; .code = '+str(code)
            +'; .files = [{ .path = "state.json"; .state = '+selected+'; }]; }')


program = """%%start
  i8(i8) pick = fn(entry) {{ core.{directive}(entry != 3, {child}); entry }};
  i8(i8) forward = fn(entry) {{
    core.require({parent}, {before});
    if (entry > 0) {{ pick(entry) }} else {{ 9 }}
  }};
  i8 saved = forward({entry});
  core.require(saved != {wanted}, {after});
%%end
"""
variants = (
  ("child-require", "require", "entry <= 3", 3, 3, 231, b"CHILD", b"CHILDAFTER", True, True),
  ("child-narrow",  "narrow",  "entry <= 3", 3, 3, 231, b"CHILD", b"CHILD", True, True),
  ("parent-first",  "require", "entry < 3",  3, 3, 230, b"PARENT", b"PARENTCHILDAFTER", False, True),
  ("parent-first-narrow", "narrow", "entry < 3", 3, 3, 230, b"PARENT", b"PARENTCHILD", False, True),
  ("inactive", "require","entry <= 3", 0,9, 232,b"AFTER",b"AFTER",False,False),
  ("proved", "require","entry <= 3", 2,3, 0,b"",b"",False,False),
)
with tempfile.TemporaryDirectory(prefix="dev3-integer-tail-") as tmp:
    root=Path(tmp); (root/"src").mkdir()
    for target in ("native","wasm-wasip1"):
      (root/"wosy.toml").write_text(manifest.format(output=target))
      for label,directive,parent,value,wanted,code,first,full,first_file,full_file in variants:
        (root/"src/main.w").write_text(program.format(directive=directive,parent=parent,entry=value,
          wanted=wanted,child=state_report(231,"CHILD","entry"),before=report(230,"PARENT"),
          after=report(232,"AFTER")))
        for scope in ("--main-flow-only","--declared-package"):
          for quota in ((),("--all-errors",)):
            proc=subprocess.run([cli,"check",scope,*quota],cwd=root,capture_output=True,timeout=15)
            file=root/".wosy/outputs/check/state.json"
            got=file.read_bytes() if file.exists() else None
            dormant = label == "inactive" and scope == "--declared-package" and quota
            # Declared-package can prove the dormant child separately after the
            # reached path; main-flow must never use that independent report.
            expect_state = full_file if quota else first_file
            expect=b'{"type":{"kind":"i8"},"value":3}\n' if expect_state or dormant else None
            stderr = b"AFTERCHILD" if dormant else full if quota else first
            ok=(proc.returncode,proc.stderr,proc.stdout,got)==(code,stderr,b"",expect)
            print(target,label,scope,quota,ok,proc.returncode,proc.stderr,got,flush=True)
            assert ok, proc
            if file.exists():
              file.unlink()
              for folder in file.parents:
                if folder==root: break
                folder.rmdir()
            assert {str(item.relative_to(root)) for item in root.rglob("*")} == {"src","src/main.w","wosy.toml"}
