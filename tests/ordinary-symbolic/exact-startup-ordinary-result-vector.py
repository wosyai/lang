"""Install one ordered, checked startup result vector and discard unused slots."""
from itertools import product
from pathlib import Path
import subprocess, sys, tempfile
cli=Path(sys.argv[1]).resolve(strict=True)
manifest = '''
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

def reject(code, label, paths=""):
    return f'{{ .stdout = ""; .stderr = "{label}"; .code = {code}; .files = [{paths}]; }}'

count=0
with tempfile.TemporaryDirectory(prefix="dev3-module-vector-") as directory:
    root=Path(directory); (root/"src").mkdir()
    source=root/"src/main.w"; target_provider=root/"src/aux.w"
    results = ("alpha","beta","gamma")
    shape="(i8,i8,i8)(i8) levels = fn(level) { level, 5, level };"
    for target,qualified,length in product(("native","wasm-wasip1"),(False,True),(1,2,3)):
        provider="n = namespace app \"aux.w\";" if qualified else shape
        call="n.levels" if qualified else "levels"
        if qualified: target_provider.write_text(f"%%start\n{shape}\n%%end")
        else: target_provider.unlink(missing_ok=True)
        (root/"wosy.toml").write_text(manifest.format(output=target))
        receivers=", ".join("i8 "+name for name in results[:length])
        witness=", ".join(f'{{ .path = "{name}.json"; .state = {name}; }}' for name in results[:length])
        source.write_text(f"""%%start
{provider}
i8 sample=2;
{receivers} = {call}(sample);
core.require(alpha < 0, {reject(192,"VECTOR",witness)});
%%end""")
        parse=subprocess.run([cli,"parse"],cwd=root,capture_output=True,timeout=20)
        for scope,quota in product(((),("--main-flow-only",),("--declared-package",),("--dependencies",)),
                                   ((),("--max-errors","2"),("--all-errors",))):
            proc=subprocess.run([cli,"check",*scope,*quota],cwd=root,capture_output=True,timeout=20)
            output=root/".wosy/outputs/check"
            files={p.name:p.read_bytes() for p in output.glob("*.json")}
            for f in output.glob("*.json"): f.unlink()
            selected = {name+".json": f'{{"type":{{"kind":"i8"}},"value":{value}}}\n'.encode()
                        for name,value in zip(results[:length], (2,5,2))}
            assert (parse.returncode,proc.returncode,proc.stdout,proc.stderr,files) == (0,192,b"",b"VECTOR",selected), (
                target,qualified,length,scope,quota,parse,proc,files
            )
            count+=1
print(f"{count} exact startup result-vector prefix checks passed")

# A startup call may report and continue (Require), or leave no initialized
# values (Narrow). A discarded trailing result cannot bypass that decision.
count=0
with tempfile.TemporaryDirectory(prefix="dev3-module-vector-obligations-") as directory:
    root=Path(directory)
    (root/"src").mkdir()
    source=root/"src/main.w"
    provider=root/"src/aux.w"
    for target,qualified,directive,point in product(("native","wasm-wasip1"),
                                                    (False,True),("require","narrow"),(-1,2)):
        (root/"wosy.toml").write_text(manifest.format(output=target),encoding="utf-8")
        callee=f"""(i8,i8,i8)(i8) levels = fn(value) {{
    core.{directive}(value > 0, {reject(190,"PROVIDER")});
    value, 5, value
}};"""
        if qualified:
            provider.write_text(f"%%start\n{callee}\n%%end",encoding="utf-8")
            declaration='n = namespace app "aux.w";'
            call="n.levels"
        else:
            provider.unlink(missing_ok=True)
            declaration=callee
            call="levels"
        source.write_text(f"""%%start
{declaration}
i8 sample={point};
i8 alpha,i8 beta = {call}(sample);
core.require(beta == 5, {reject(194,"LOST")});
core.require(alpha > 0, {reject(195,"CONTINUED")});
%%end""",encoding="utf-8")
        for scope,quota in product(((),("--main-flow-only",),("--declared-package",),("--dependencies",)),
                                   ((),("--max-errors","2"),("--all-errors",))):
            proc=subprocess.run([cli,"check",*scope,*quota],cwd=root,capture_output=True,timeout=20)
            expected=((0,b"") if point>0 else
                (190,b"PROVIDER" if directive=="narrow" or not quota else b"PROVIDERCONTINUED"))
            assert (proc.returncode,proc.stderr,proc.stdout)==(*expected,b""), (target,qualified,directive,point,scope,quota,proc)
            count+=1
print(f"{count} exact startup vector obligation checks passed")
