"""Check that an ordinary allocation preserves its original symbolic array length."""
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


# A runtime extent is an authored value captured at allocation. It must be
# provably the same value when queried, even while the value is symbolic.
with tempfile.TemporaryDirectory(prefix="dev3-symbolic-array-length-") as directory:
    root=Path(directory); (root/"src").mkdir()
    out=root/".wosy/outputs/check"
    total=0
    for target,reached in product(("native","wasm-wasip1"),(None,2,5)):
        (root/"wosy.toml").write_text(manifest.format(output=target),encoding="utf-8")
        launcher="" if reached is None else f"audit({reached});"
        (root/"src/main.w").write_text(f"""%%start
unit(u64) audit=fn(count) {{
    core.narrow(count >= 2,{report(190,"LOWER")});
    core.narrow(count <= 5,{report(191,"UPPER")});
    i8[count] sample_array;
    u64 count_observed=core.array_len(&sample_array);
    core.require(count_observed == count,{report(194,"LOST-LENGTH")});
    core.require(count_observed >= 4,{report(195,"DENSITY","count_observed")});
}};
{launcher}
%%end""",encoding="utf-8")
        for scope,quota in product(((),("--main-flow-only",),("--declared-package",)),
                                   ((),("--max-errors","2"),("--all-errors",))):
            proc=subprocess.run([cli,"check",*scope,*quota],cwd=root,capture_output=True,timeout=20)
            files={p.name:p.read_bytes() for p in out.glob("*.json")}
            if reached==5 or (reached is None and scope==("--main-flow-only",)):
                expected=(0,b"",b"",{})
            else:
                value=(b'{"type":{"kind":"u64"},"value":{"kind":"range","minimum":2,"maximum":3}}\n'
                       if reached is None else b'{"type":{"kind":"u64"},"value":2}\n')
                expected=(195,b"",b"DENSITY",{"sample.json":value})
            assert (proc.returncode,proc.stdout,proc.stderr,files)==expected, (target,reached,scope,quota,proc,files)
            for p in out.glob("*.json"): p.unlink()
            total+=1
print(f"{total} exact symbolic array length checks preserve actual allocation coordinates")

# A runtime extent is an authored value captured at allocation. It must be
# provably the same value when queried, even while the value is symbolic.
with tempfile.TemporaryDirectory(prefix="dev3-symbolic-array-length-") as directory:
    root=Path(directory); (root/"src").mkdir()
    out=root/".wosy/outputs/check"
    total=0
    for target,reached,length in product(("native","wasm-wasip1"),(None,2,5),("count+1","count+2-1")):
        (root/"wosy.toml").write_text(manifest.format(output=target),encoding="utf-8")
        launcher="" if reached is None else f"audit({reached});"
        (root/"src/main.w").write_text(f"""%%start
unit(u64) audit=fn(count) {{
    core.narrow(count >= 2,{report(190,"LOWER")});
    core.narrow(count <= 5,{report(191,"UPPER")});
    i8[{length}] sample_array;
    u64 count_observed=core.array_len(&sample_array);
    core.require(count_observed > count,{report(194,"LOST-LENGTH")});
    core.require(count_observed >= 5,{report(195,"DENSITY","count_observed")});
}};
{launcher}
%%end""",encoding="utf-8")
        for scope,quota in product(((),("--main-flow-only",),("--declared-package",)),
                                   ((),("--max-errors","2"),("--all-errors",))):
            proc=subprocess.run([cli,"check",*scope,*quota],cwd=root,capture_output=True,timeout=20)
            files={p.name:p.read_bytes() for p in out.glob("*.json")}
            if reached==5 or (reached is None and scope==("--main-flow-only",)):
                expected=(0,b"",b"",{})
            else:
                value=(b'{"type":{"kind":"u64"},"value":{"kind":"range","minimum":3,"maximum":4}}\n'
                       if reached is None else b'{"type":{"kind":"u64"},"value":3}\n')
                expected=(195,b"",b"DENSITY",{"sample.json":value})
            assert (proc.returncode,proc.stdout,proc.stderr,files)==expected, (target,reached,scope,quota,proc,files)
            for p in out.glob("*.json"): p.unlink()
            total+=1
print(f"{total} exact computed allocation lengths remain attached to the original input")
# A runtime extent is an authored value captured at allocation. It must be
# provably the same value when queried, even while the value is symbolic.
with tempfile.TemporaryDirectory(prefix="dev3-symbolic-array-length-") as directory:
    root=Path(directory); (root/"src").mkdir()
    out=root/".wosy/outputs/check"
    total=0
    for target,reached in product(("native","wasm-wasip1"),(None,2,5)):
        (root/"wosy.toml").write_text(manifest.format(output=target),encoding="utf-8")
        launcher="" if reached is None else f"audit({reached});"
        (root/"src/main.w").write_text(f"""%%start
unit(u64) audit=fn(count) {{
    core.narrow(count >= 2,{report(190,"LOWER")});
    core.narrow(count <= 5,{report(191,"UPPER")});
    u64 chosen=count;
    i8[chosen] sample_array;
    chosen=9;
    u64 count_observed=core.array_len(&sample_array);
    core.require(count_observed == count,{report(194,"LOST-LENGTH")});
    core.require(chosen == 9,{report(193,"WRITE")});
    core.require(count_observed != chosen,{report(192,"RETARGETED")});
    core.require(count_observed >= 4,{report(195,"DENSITY","count_observed")});
}};
{launcher}
%%end""",encoding="utf-8")
        for scope,quota in product(((),("--main-flow-only",),("--declared-package",)),
                                   ((),("--max-errors","2"),("--all-errors",))):
            proc=subprocess.run([cli,"check",*scope,*quota],cwd=root,capture_output=True,timeout=20)
            files={p.name:p.read_bytes() for p in out.glob("*.json")}
            if reached==5 or (reached is None and scope==("--main-flow-only",)):
                expected=(0,b"",b"",{})
            else:
                value=(b'{"type":{"kind":"u64"},"value":{"kind":"range","minimum":2,"maximum":3}}\n'
                       if reached is None else b'{"type":{"kind":"u64"},"value":2}\n')
                expected=(195,b"",b"DENSITY",{"sample.json":value})
            assert (proc.returncode,proc.stdout,proc.stderr,files)==expected, (target,reached,scope,quota,proc,files)
            for p in out.glob("*.json"): p.unlink()
            total+=1
print(f"{total} exact checks preserve extent after a lexical length change")

# A runtime extent is an authored value captured at allocation. It must be
# provably the same value when queried, even while the value is symbolic.
with tempfile.TemporaryDirectory(prefix="dev3-symbolic-array-length-") as directory:
    root=Path(directory); (root/"src").mkdir()
    out=root/".wosy/outputs/check"
    total=0
    for target,reached in product(("native","wasm-wasip1"),(None,2,5)):
        (root/"wosy.toml").write_text(manifest.format(output=target),encoding="utf-8")
        launcher="" if reached is None else f"audit({reached});"
        (root/"src/main.w").write_text(f"""%%start
unit(u64) audit=fn(count) {{
    core.narrow(count >= 2,{report(190,"LOWER")});
    core.narrow(count <= 5,{report(191,"UPPER")});
    u64 chosen=count;
    i8[chosen+1] sample_array;
    chosen=9;
    u64 count_observed=core.array_len(&sample_array);
    core.require(count_observed > count,{report(194,"LOST-LENGTH")});
    core.require(chosen == 9,{report(193,"WRITE")});
    core.require(count_observed != chosen,{report(192,"RETARGETED")});
    core.require(count_observed >= 5,{report(195,"DENSITY","count_observed")});
}};
{launcher}
%%end""",encoding="utf-8")
        for scope,quota in product(((),("--main-flow-only",),("--declared-package",)),
                                   ((),("--max-errors","2"),("--all-errors",))):
            proc=subprocess.run([cli,"check",*scope,*quota],cwd=root,capture_output=True,timeout=20)
            files={p.name:p.read_bytes() for p in out.glob("*.json")}
            if reached==5 or (reached is None and scope==("--main-flow-only",)):
                expected=(0,b"",b"",{})
            else:
                value=(b'{"type":{"kind":"u64"},"value":{"kind":"range","minimum":3,"maximum":4}}\n'
                       if reached is None else b'{"type":{"kind":"u64"},"value":3}\n')
                expected=(195,b"",b"DENSITY",{"sample.json":value})
            assert (proc.returncode,proc.stdout,proc.stderr,files)==expected, (target,reached,scope,quota,proc,files)
            for p in out.glob("*.json"): p.unlink()
            total+=1
print(f"{total} exact checks preserve a computed extent after a lexical length change")
