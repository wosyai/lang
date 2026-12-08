"""Bound scalar child returns preserve exact preimages in ordinary Check."""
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
def state(ty, value):
    return ('{"type":{"kind":"'+ty+'"},"value":'+value+'}\n').encode()
first_then_child = f"""%%start
    i8(i8) transform = fn(value) {{
        if (value < 0) {{ 13 }} else {{ value }}
    }};
    i8(i8) checked = fn(input) {{
        i8 selected = transform(input);
        if (selected == 0) {{ core.require(input == 0, {report(29,"WIDENED-IDENTITY")}); }};
        if (selected == 13) {{ core.require(input >= 0, {state_report(32,"EXACT-NEGATIVE","input")}); }};
        selected
    }};
    %%end"""
variants=(
    ("bound-identity-guard",first_then_child.replace("if (value < 0) { 13 } else { value }", "value")
        .replace("input >= 0", "input == 13"),0,b"",b"",None,None,False),
    ("bound-scalar-exact-preimage",first_then_child,32,b"EXACT-NEGATIVE",b"",
        state("i8",'{"kind":"range","minimum":-128,"maximum":-1}'),None,False),
    ("bound-scalar-no-failure",first_then_child.replace("input >= 0", "input < 0 || input == 13"),0,b"",b"",None,None,False),
    ("bound-wide-scalar-exact-preimage",first_then_child.replace("i8", "i64"),32,b"EXACT-NEGATIVE",b"",
        state("i64",'{"kind":"range","minimum":-9223372036854775808,"maximum":-1}'),None,False),
    ("bound-wide-scalar-no-failure",first_then_child.replace("i8", "i64").replace("input >= 0", "input < 0 || input == 13"),
        0,b"",b"",None,None,False),
)
count=0
with tempfile.TemporaryDirectory(prefix="dev3-conditional-locals-") as work:
    root=Path(work); (root/"src").mkdir()
    for target in ("native","wasm-wasip1"):
        (root/"wosy.toml").write_text(manifest.format(output=target))
        for name, source, code, first, extra, data, data2, reached in variants:
            (root/"src/main.w").write_text(source)
            for scope in (("--main-flow-only",), ("--declared-package",), ()):
                for quota in ((),("--all-errors",)):
                    result=subprocess.run([cli,"check",*scope,*quota],cwd=root,capture_output=True,timeout=20)
                    out=root/".wosy/outputs/check"
                    files={p.name:p.read_bytes() for p in out.glob("*.json")}
                    selected=reached or scope!=("--main-flow-only",)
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
print(f"{count} exact independent bound scalar Check cases passed")
