"""A projected call must prove which original inputs it drops."""
from pathlib import Path
import subprocess, sys, tempfile

cli=Path(sys.argv[1]).resolve()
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
def report(code,label,selection=None):
    files = '[]' if selection is None else '[{ .path = "' + selection[0] + '"; .state = '+selection[1]+'; }]'
    return '{ .stdout = ""; .stderr = "'+label+'"; .code = '+str(code)+'; .files = '+files+'; }'
def interval(minimum,maximum):
    return f'{{"type":{{"kind":"i8"}},"value":{{"kind":"range","minimum":{minimum},"maximum":{maximum}}}}}\n'.encode()
positive_partial = f"""%%start
    i8(i8) retain = fn(input) {{
        core.narrow(input >= 2, {report(190,"NARROW-UNEXPECTED")});
        input
    }};
    unit(i8) check = fn(input) {{
        i8 output = retain(input);
        core.require(input >= 2, {report(191,"CALLER-UNPRUNED")});
        core.require(output < 2, {report(192,"SURVIVORS",("state.json","output"))});
    }};
%%end"""
empty_row = f"""%%start
    i8(i8) retain = fn(input) {{
        core.narrow(input <= 0, {report(193,"REACHED-NARROW",("state.json","input"))});
        input
    }};
    unit(i8) check = fn(input) {{
        if (input > 0) {{
            i8 output = retain(input);
            core.require(output > 127, {report(194,"DEAD-RETURN")});
        }} else {{
            core.require(input > 0, {report(195,"SIBLING",("branch.json","input"))});
        }};
    }};
%%end"""
full_pass = positive_partial.replace('output < 2','output >= 2')
cases = (
    ("partial-checked-preimage",positive_partial,192,b"SURVIVORS",b"",{"state.json":interval(2,127)},{}),
    ("partial-checked-success",full_pass,0,b"",b"",{},{}),
    ("empty-child-preserves-sibling",empty_row,193,b"REACHED-NARROW",b"SIBLING",
        {"state.json":interval(1,127)},{"branch.json":interval(-128,0)}),
)
count=0
with tempfile.TemporaryDirectory(prefix="dev3-projected-narrow-") as path:
    root=Path(path)
    (root/"src").mkdir()
    for target in ("native","wasm-wasip1"):
        (root/"wosy.toml").write_text(manifest.format(output=target))
        for name,text,code,stderr,later,files,other in cases:
            (root/"src/main.w").write_text(text)
            for scope in ((),("--main-flow-only",),("--declared-package",)):
                for quota in ((),("--all-errors",)):
                    run=subprocess.run([cli,"check",*scope,*quota],cwd=root,capture_output=True,timeout=20)
                    output=root/".wosy/outputs/check"
                    observed={p.name:p.read_bytes() for p in output.glob("*.json")}
                    print(target,name,scope,quota,run.returncode,run.stderr,observed,flush=True)
                    if scope == ("--main-flow-only",):
                        assert (run.returncode,run.stdout,run.stderr,observed) == (0,b"",b"",{}),run
                    else:
                        assert (run.returncode,run.stdout,run.stderr) == (code,b"",stderr+(later if quota else b"")),run
                        assert observed == (files|other if quota else files),observed
                    for p in output.glob("*.json"): p.unlink()
                    count+=1
print(f"{count} exact projected Narrow cases passed")
