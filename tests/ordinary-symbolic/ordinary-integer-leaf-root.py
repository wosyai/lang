"""Closed integer root obligations in ordinary Check history."""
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
pure_int_symbolic = f"""%%start
    i8(i8) pick = fn(input) {{
        core.require(input >= 0, {state_report(33,"SYMBOLIC-INTEGER-ROOT","input")});
        if (input < 0) {{ 9 }} else {{ input }}
    }};
    %%end"""
pure_int_guard = f"""%%start
    i8(i8) pick = fn(input) {{
        core.narrow(input >= 0, {report(33,"PRUNE")});
        if (input < 0) {{ 9 }} else {{ input }}
    }};
    %%end"""
multiple_leaves = f"""%%start
    i8(i8) alpha = fn(input) {{
        core.require(input >= 0, {state_report(33,"FIRST-LEAF","input")});
        if (input < 0) {{ 9 }} else {{ input }}
    }};
    i8(i8) beta = fn(input) {{
        core.require(input != 4, {state_report(34,"NEXT-LEAF","input").replace("state.json","constant.json")});
        input
    }};
    %%end"""
def state(ty, value):
    return ('{"type":{"kind":"'+ty+'"},"value":'+value+'}\n').encode()
variants=(
    ("closed-return-refuted",pure_int_symbolic,33,b"SYMBOLIC-INTEGER-ROOT",b"",
        state("i8",'{"kind":"range","minimum":-128,"maximum":-1}'),None,False),
    ("closed-return-ordered-roots",multiple_leaves,33,b"FIRST-LEAF",b"NEXT-LEAF",
        state("i8",'{"kind":"range","minimum":-128,"maximum":-1}'),
        state("i8",'4'),False),
    ("closed-return-proved",pure_int_guard,0,b"",b"",None,None,False),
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
print(f"{count} exact closed integer leaf checks passed")
