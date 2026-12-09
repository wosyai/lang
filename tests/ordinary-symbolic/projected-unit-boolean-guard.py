"""Preserve the lexical row when a projected Unit branches on a typed Boolean child."""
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
def bounds(axis, low, high):
    return (f'core.narrow({axis} >= {low}, {report(64,"RANGE")});\n'
            f'core.narrow({axis} <= {high}, {report(64,"RANGE")});')

variants={}
for op,test in (('safe','entry >= 0'),('failure','entry >= -2'),('and','entry < 0 && entry >= -2'),('or','entry >= 0 || entry >= -2'), ('whole','entry >= -4')):
 helper='bool(i8) negative = fn(entry) { if (entry < 0) { true } else { false } };'
 src=f'''%%start
 {helper}
 unit(i8) verify = fn(entry) {{
   {bounds('entry',-4,4)}
   if (({test}) && negative(entry)) {{ core.require(entry >= 0, {report(137,'NEGATIVE')}); }};
 }};
 %%end'''
 variants[op]=src
variants['direct-refinement-pass'] = variants['whole'].replace('core.require(entry >= 0', 'core.require(entry < 0')
variants['direct-refinement-fail'] = variants['whole'].replace('core.require(entry >= 0', 'core.require(entry < -2')
with tempfile.TemporaryDirectory(prefix="dev3-0430-guard-") as work:
 r=Path(work);(r/"src").mkdir()
 for target in ("native","wasm-wasip1"):
  (r/"wosy.toml").write_text(manifest.format(output=target))
  for name,body in variants.items():
   (r/"src"/"main.w").write_text(body)
   for quota in ((),("--all-errors",)):
    proc=subprocess.run([cli,"check","--declared-package",*quota],cwd=r,capture_output=True,timeout=15)
    expected=(0, b"") if name in {"safe", "direct-refinement-pass"} else (137, b"NEGATIVE")
    print(target,name,quota,proc.returncode,proc.stderr,flush=True)
    assert (proc.returncode, proc.stderr) == expected and not proc.stdout, (name, proc)
    assert {str(item.relative_to(r)) for item in r.rglob("*")} == {"src","src/main.w","wosy.toml"}
