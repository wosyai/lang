"""A single ordinary integer assertion can observe a sum of independent full-width inputs."""
from itertools import product
import json
import json
from pathlib import Path
import subprocess
import sys
import tempfile

cli = Path(sys.argv[1]).resolve(strict=True)
manifest = """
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
"""


def report(code, label):
    return f'{{ .stdout = ""; .stderr = "{label}"; .code = {code}; .files = []; }}'




cap = 1<<50
with tempfile.TemporaryDirectory(prefix="dev3-exact-multiple-input-extrema") as directory:
    root = Path(directory)
    (root/"src").mkdir()
    checks = 0
    for target, ty, dim, shape in product(("native","wasm-wasip1"),("i64","i128","u64","u128"),
                                           (3,4,7),("bounded","limit","lattice")):
        names=tuple(f"v{i}" for i in range(dim))
        deny=report(213,"IMPOSSIBLE")
        no=report(212,"LIMIT")
        trace = ",".join(f'{{ .path = "{name}.json"; .state = {name}; }}' for name in names)
        no=no.replace(".files = []",f".files = [{trace}]")
        prefix = "\n".join(f"core.narrow({name} >= 0, {deny}); core.narrow({name} <= {cap}, {deny});" for name in names)
        compute = "\n".join(f"{ty} s{i}=v{i}+{'v0' if i==1 else 's'+str(i-1)};" for i in range(1,dim))
        upper = dim*cap
        if shape == "lattice":
            predicate = f"{ty} scaled = s{dim-1} * 4; core.require(scaled != 3, {no});"
        else:
            bound = upper-(shape == "limit")
            additional = report(211,"NEXT")
            predicate = (f"core.require(s{dim-1} <= {bound}, {no}); "
                         f"core.require(s{dim-1} <= {bound}, {additional});")
        code = f"""%%start
unit({','.join([ty]*dim)}) compute = fn({','.join(names)}) {{ {prefix} {compute} {predicate} }};
%%end"""
        (root/"wosy.toml").write_text(manifest.format(output=target))
        (root/"src/main.w").write_text(code)
        scopes = ((), ("--main-flow-only",), ("--declared-package",))
        quotas = ((), ("--max-errors","2"), ("--all-errors",))
        for scope, quota in product(scopes, quotas):
            proc = subprocess.run([cli,"check",*scope,*quota],cwd=root,capture_output=True,timeout=20)
            expected = (0,b"",b"")
            publish = shape == "limit" and scope != ("--main-flow-only",)
            if publish: expected = (212,b"",b"LIMIT"+(b"NEXT" if quota else b""))
            assert (proc.returncode,proc.stdout,proc.stderr)==expected,(target,ty,dim,shape,scope,quota,proc)
            outputs = root/".wosy/outputs/check"
            files = {file.stem:json.loads(file.read_text()) for file in outputs.glob("*.json")}
            expected_files = {name:{"type":{"kind":ty},"value":cap} for name in names} if publish else {}
            assert files == expected_files, (target,ty,dim,shape,scope,quota,files)
            for file in outputs.glob("*.json"): file.unlink()
            checks += 1
print(f"{checks} exact many-input arithmetic requirements and authored extremum witnesses")
