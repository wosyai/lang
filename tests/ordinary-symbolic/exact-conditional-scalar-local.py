"""Exact conditional scalar binding preimages in ordinary Check history."""
from pathlib import Path
import subprocess, sys, tempfile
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
def state_report(code,label,selected):
    return ('{ .stdout = ""; .stderr = "'+label+'"; .code = '+str(code)
        +'; .files = [{ .path = "state.json"; .state = '+selected+'; }]; }')
conditional_binding_symbolic = f"""%%start
    unit(i8) check = fn(input) {{
        i8 selected = if (input < 0) {{ 13 }} else {{ input }};
        if (selected == 0) {{
            core.require(input == 0, {report(238,"BIND-UNREASONED")});
            core.require(input != 0, {state_report(239,"BIND-IDENTITY","input")});
        }};
        if (selected == 13) {{
            core.require(input >= 0, {state_report(240,"BIND-CONSTANT","input").replace("state.json","constant.json")});
        }};
    }};
    %%end"""
conditional_binding_bool = f"""%%start
    unit(i8) startup = fn(input) {{
        bool selected = if (input > 0) {{ true }} else {{ false }};
        if (selected) {{ core.require(false, {report(241,"WRONG-BOOL-BIND")}); }};
        core.require(selected, {state_report(242,"FALSE-BIND","selected")});
    }};
    startup(0);
    %%end"""
conditional_binding_narrowed = f"""%%start
    unit(i8) check = fn(input) {{
        core.narrow(input >= 0, {report(243,"BIND-PRIOR-UNPUBLISHED")});
        i8 selected = if (input < 0) {{ input + 1 }} else {{ input }};
        core.require(selected < 0, {state_report(244,"BIND-ONLY-REACHED","selected")});
    }};
    %%end"""

def state(ty, value):
    return ('{"type":{"kind":"'+ty+'"},"value":'+value+'}\n').encode()
variants=(
    ("preimages",conditional_binding_symbolic,239,b"BIND-IDENTITY",b"BIND-CONSTANT",
        state("i8","0"),state("i8",'{"kind":"range","minimum":-128,"maximum":-1}'),False),
    ("selected-false",conditional_binding_bool,242,b"FALSE-BIND",b"",state("bool","false"),None,True),
    ("pruned-operand",conditional_binding_narrowed,244,b"BIND-ONLY-REACHED",b"",
        state("i8",'{"kind":"range","minimum":0,"maximum":127}'),None,False),
    ("proved-preimages",conditional_binding_symbolic.replace(
        'core.require(input != 0,', 'core.require(input == 0,').replace(
        'core.require(input >= 0,', 'core.require(input <= 13,'),
        0,b"",b"",None,None,False),
)
count=0
with tempfile.TemporaryDirectory(prefix="dev3-conditional-locals-") as work:
    root=Path(work); (root/"src").mkdir()
    for target in ("native","wasm-wasip1"):
        (root/"wosy.toml").write_text(manifest.format(output=target))
        for name, source, code, first, extra, data, data2, reached in variants:
            (root/"src/main.w").write_text(source)
            for scope in ("--main-flow-only","--declared-package"):
                for quota in ((),("--all-errors",)):
                    result=subprocess.run([cli,"check",scope,*quota],cwd=root,capture_output=True,timeout=20)
                    out=root/".wosy/outputs/check"
                    files={p.name:p.read_bytes() for p in out.glob("*.json")}
                    selected=reached or scope=="--declared-package"
                    print(target,name,scope,quota,result.returncode,result.stderr,files,flush=True)
                    if selected:
                        assert result.returncode==code and result.stderr==first+(extra if quota else b""),result
                        expected={"state.json":data} if data is not None else {}
                        if data2 is not None and quota: expected["constant.json"]=data2
                        assert files==expected,(files,expected)
                    else:
                        assert result.returncode==0 and not result.stderr and not files,result
                    assert not result.stdout,result
                    for f in out.glob("*.json"): f.unlink()
                    count+=1
print(f"{count} exact conditional scalar binding checks passed")
