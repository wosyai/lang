"""Exact old and new contextual integer bindings in ordinary Check history."""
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
contextual_counter = f"""%%start
    unit(u8) debit = fn(initial) {{
        core.narrow(initial == 1 || initial == 3, {report(1,"PRUNE")});
        u8 core.context.remaining = initial;
        u8 previous = core.context.remaining;
        core.context.remaining = core.context.remaining - 1;
        u8 current = core.context.remaining;
        if (current == 2) {{
            core.require(previous == 3 && initial == 3, {report(61,"LOST-PREIMAGE")});
            core.require(false, {{ .stdout = ""; .stderr = "COUNTER-DEBIT"; .code = 63; .files = [
                {{ .path = "old.json"; .state = previous; }},
                {{ .path = "new.json"; .state = core.context.remaining; }}
            ]; }});
        }} else {{
            core.require(current == 0 && previous == 1 && initial == 1, {report(59,"WRONG-DEBIT")});
        }};
    }};
    %%end"""

before = b'{"type":{"kind":"u8"},"value":3}\n'
after = b'{"type":{"kind":"u8"},"value":2}\n'
variants = (
    ("symbolic", contextual_counter, 63),
    ("reached", contextual_counter.replace("%%end", "debit(1); debit(3); %%end"), 63),
    ("unreached-write", contextual_counter.replace("%%end", "debit(1); %%end"), 0),
)
count=0
with tempfile.TemporaryDirectory(prefix="dev3-context-counter-") as work:
    root=Path(work); (root/"src").mkdir()
    for target in ("native","wasm-wasip1"):
        (root/"wosy.toml").write_text(manifest.format(output=target))
        for name, sourcetext, expected in variants:
            (root/"src/main.w").write_text(sourcetext)
            for scope in ("--main-flow-only","--declared-package"):
                for quota in ((),("--all-errors",)):
                    result=subprocess.run([cli,"check",scope,*quota],cwd=root,capture_output=True,timeout=20)
                    out=root/".wosy/outputs/check"
                    files={p.name:p.read_bytes() for p in out.glob("*.json")}
                    code=0 if name=="symbolic" and scope=="--main-flow-only" else expected
                    print(target,name,scope,quota,result.returncode,result.stderr,files,flush=True)
                    if code==63:
                        assert result.returncode==63 and result.stderr==b"COUNTER-DEBIT" and files=={"old.json":before,"new.json":after},result
                    else:
                        assert result.returncode==0 and not result.stderr and not files,result
                    assert not result.stdout,result
                    for f in out.glob("*.json"):
                        f.unlink()
                    count+=1
print(f"{count} exact contextual counter checks passed")
