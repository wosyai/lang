"""Expose joint output aliases of a direct typed call in a symbolic lexical scope."""
from itertools import product
from pathlib import Path
import subprocess
import sys
import tempfile

cli = Path(sys.argv[1]).resolve(strict=True)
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

def report(code, label, expression=None):
    files = "[]" if expression is None else f'[{{ .path = "sample.json"; .state = {expression}; }}]'
    return f'{{ .stdout = ""; .stderr = "{label}"; .code = {code}; .files = {files}; }}'



# A separately authored Unit obligation is ordered inside a grouped call.
# When the concrete group prunes before calling the helper, normal Check can
# still diagnose that genuinely unused callable as its own package root.
with tempfile.TemporaryDirectory(prefix="dev3-nested-ordered-group-") as directory:
    root=Path(directory); (root/"src").mkdir()
    out=root/".wosy/outputs/check"
    count=0
    for target,point in product(("native","wasm-wasip1"),(0,1,2,120)):
        (root/"wosy.toml").write_text(manifest.format(output=target),encoding="utf-8")
        (root/"src/main.w").write_text(f"""%%start
unit(i8) helper=fn(input) {{
    core.require(input > 1,{report(191,"HELPER")});
}};
(i8,i8)(i8) pack=fn(a) {{
    core.narrow(a > 0,{report(190,"PRUNED")});
    helper(a);
    core.require(a < 120,{report(192,"GROUP")});
    a,a
}};
unit(i8) audit=fn(input) {{
    i8 first,i8 second=pack(input);
    core.require(first == second,{report(194,"DETACHED")});
    core.require(second < 0,{report(195,"RESULT","second")});
}};
audit({point});
%%end""",encoding="utf-8")
        for scope,quota in product(((),("--main-flow-only",),("--declared-package",)),
                                   ((),("--max-errors","2"),("--all-errors",))):
            proc=subprocess.run([cli,"check",*scope,*quota],cwd=root,capture_output=True,timeout=20)
            files={p.name:p.read_bytes() for p in out.glob("*.json")}
            result={"sample.json":b'{"type":{"kind":"i8"},"value":%d}\n' % point}
            if point==0:
                expected=(190,b"",b"PRUNED" if not quota or scope==("--main-flow-only",) else b"PRUNEDHELPER",{})
            elif point==1:
                expected=(191,b"",b"HELPERRESULT",result) if quota else (191,b"",b"HELPER",{})
            elif point==120:
                expected=(192,b"",b"GROUPRESULT",result) if quota else (192,b"",b"GROUP",{})
            else:
                expected=(195,b"",b"RESULT",result)
            assert (proc.returncode,proc.stdout,proc.stderr,files)==expected,(target,point,scope,quota,proc,files)
            for p in out.glob("*.json"): p.unlink()
            count+=1
print(f"{count} exact grouped nested calls preserved source order and typed continuation")

# A module initializer receives the same authored results and child history.
# When the concrete group prunes before calling the helper, normal Check can
# still diagnose that genuinely unused callable as its own package root.
with tempfile.TemporaryDirectory(prefix="dev3-nested-ordered-group-") as directory:
    root=Path(directory); (root/"src").mkdir()
    out=root/".wosy/outputs/check"
    count=0
    for target,point in product(("native","wasm-wasip1"),(0,1,2,120)):
        (root/"wosy.toml").write_text(manifest.format(output=target),encoding="utf-8")
        (root/"src/main.w").write_text(f"""%%start
unit(i8) helper=fn(input) {{
    core.require(input > 1,{report(191,"HELPER")});
}};
(i8,i8)(i8) pack=fn(a) {{
    core.narrow(a > 0,{report(190,"PRUNED")});
    helper(a);
    core.require(a < 120,{report(192,"GROUP")});
    a,a
}};
i8 first,i8 second=pack({point});
core.require(first == second,{report(194,"DETACHED")});
core.require(second < 0,{report(195,"RESULT","second")});
%%end""",encoding="utf-8")
        for scope,quota in product(((),("--main-flow-only",),("--declared-package",)),
                                   ((),("--max-errors","2"),("--all-errors",))):
            proc=subprocess.run([cli,"check",*scope,*quota],cwd=root,capture_output=True,timeout=20)
            files={p.name:p.read_bytes() for p in out.glob("*.json")}
            result={"sample.json":b'{"type":{"kind":"i8"},"value":%d}\n' % point}
            if point==0:
                expected=(190,b"",b"PRUNED" if not quota or scope==("--main-flow-only",) else b"PRUNEDHELPER",{})
            elif point==1:
                expected=(191,b"",b"HELPERRESULT",result) if quota else (191,b"",b"HELPER",{})
            elif point==120:
                expected=(192,b"",b"GROUPRESULT",result) if quota else (192,b"",b"GROUP",{})
            else:
                expected=(195,b"",b"RESULT",result)
            assert (proc.returncode,proc.stdout,proc.stderr,files)==expected,(target,point,scope,quota,proc,files)
            for p in out.glob("*.json"): p.unlink()
            count+=1
print(f"{count} exact module-scope grouped nested calls preserved source order and typed continuation")

# A passing reached helper activation prevents an unrelated unused helper
# root; the remaining diagnostics belong to the symbolic group invocation.
with tempfile.TemporaryDirectory(prefix="dev3-nested-ordered-group-") as directory:
    root=Path(directory); (root/"src").mkdir()
    out=root/".wosy/outputs/check"
    count=0
    for target, consumer in product(("native","wasm-wasip1"),(False,True)):
        (root/"wosy.toml").write_text(manifest.format(output=target),encoding="utf-8")
        suffix = f"""unit(i8) audit=fn(input) {{
    i8 first,i8 second=pack(input);
    core.require(first == second,{report(194,"DETACHED")});
    core.require(second < 0,{report(195,"RESULT","second")});
}};""" if consumer else ""
        (root/"src/main.w").write_text(f"""%%start
unit(i8) helper=fn(input) {{
    core.require(input > 1,{report(191,"HELPER")});
}};
(i8,i8)(i8) pack=fn(a) {{
    core.narrow(a > 0,{report(190,"PRUNED")});
    helper(a);
    core.require(a < 120,{report(192,"GROUP")});
    a,a
}};
{suffix}
helper(3);
%%end""",encoding="utf-8")
        for scope,quota in product(((),("--main-flow-only",),("--declared-package",)),
                                   ((),("--max-errors","2"),("--all-errors",))):
            proc=subprocess.run([cli,"check",*scope,*quota],cwd=root,capture_output=True,timeout=20)
            files={p.name:p.read_bytes() for p in out.glob("*.json")}
            if scope==("--main-flow-only",):
                expected=(0,b"",b"",{})
            elif not quota:
                expected=(191,b"",b"HELPER",{})
            elif not consumer or quota==("--max-errors","2"):
                expected=(191,b"",b"HELPERGROUP",{})
            else:
                # Both unused functions are roots. The second failure at
                # each source site comes from the distinct audit -> pack path.
                witness=b'{"type":{"kind":"i8"},"value":{"kind":"range","minimum":1,"maximum":127}}\n'
                expected=(191,b"",b"HELPERGROUPHELPERGROUPRESULT",{"sample.json":witness})
            assert (proc.returncode,proc.stdout,proc.stderr,files)==expected,(target,consumer,scope,quota,proc,files)
            for p in out.glob("*.json"): p.unlink()
            count+=1
print(f"{count} exact grouped nested calls preserved source order and typed continuation")

# A pure typed scalar is returned to the nested group without a second invocation.
with tempfile.TemporaryDirectory(prefix="dev3-nested-scalar-group-") as directory:
    root=Path(directory); (root/"src").mkdir()
    out=root/".wosy/outputs/check"
    count=0
    for target,point in product(("native","wasm-wasip1"),(0,1,2,120)):
        (root/"wosy.toml").write_text(manifest.format(output=target),encoding="utf-8")
        (root/"src/main.w").write_text(f"""%%start
i8(i8) helper=fn(input) {{
    input
}};
(i8,i8)(i8) pack=fn(a) {{
    core.narrow(a > 0,{report(190,"PRUNED")});
    i8 returned=helper(a);
    core.require(a < 120,{report(192,"GROUP")});
    returned,a
}};
unit(i8) audit=fn(input) {{
    i8 first,i8 second=pack(input);
    core.require(first == second,{report(194,"DETACHED")});
    core.require(second < 0,{report(195,"RESULT","second")});
}};
audit({point});
%%end""",encoding="utf-8")
        for scope,quota in product(((),("--main-flow-only",),("--declared-package",)),
                                   ((),("--max-errors","2"),("--all-errors",))):
            proc=subprocess.run([cli,"check",*scope,*quota],cwd=root,capture_output=True,timeout=20)
            files={p.name:p.read_bytes() for p in out.glob("*.json")}
            result={"sample.json":b'{"type":{"kind":"i8"},"value":%d}\n' % point}
            if point==0:
                expected=(190,b"",b"PRUNED",{})
            elif point==120:
                expected=(192,b"",b"GROUPRESULT",result) if quota else (192,b"",b"GROUP",{})
            else:
                expected=(195,b"",b"RESULT",result)
            assert (proc.returncode,proc.stdout,proc.stderr,files)==expected,(target,point,scope,quota,proc,files)
            for p in out.glob("*.json"): p.unlink()
            count+=1
print(f"{count} exact grouped nested scalar calls preserved source order and typed continuation")
