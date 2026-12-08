"""Authenticated calls carry exact sum facts in both directions."""
from itertools import product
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




cap=1<<44
with tempfile.TemporaryDirectory(prefix="dev3-wide-sum-unit-history") as directory:
    root=Path(directory)
    (root/"src").mkdir()
    checks=0
    shapes=("into","returned","through-relay","counterexample","permuted","actual-rejected")
    for target, ty, layout, shape in product(("native","wasm-wasip1"),("i64","u64"),("local","import"),shapes):
        if layout=="import" and shape in ("into","actual-rejected"): continue
        (root/"wosy.toml").write_text(manifest.format(output=target))
        error=report(194,"INVALID")
        limit=report(193,"LIMIT")
        found=report(192,"REAL")
        wide="".join(f"core.narrow({name} >= 0, {error}); core.narrow({name} <= {cap}, {error});" for name in ("a","b","c"))
        form=f"{ty} pair=a+b; {ty} all=pair+c;"
        trusted_before=shape=="into"
        relation=f"core.narrow(all <= {cap},{limit});" if not trusted_before else f"core.require(all <= {cap},{error});"
        declaration=f"unit({ty},{ty},{ty}) capper=fn(a,b,c) {{ {wide} {form} {relation} }};\n"
        if layout=="import":
            (root/"src/limits.w").write_text("%%start\n"+declaration+"%%end")
            prefix='limits = namespace app "limits.w";\n'
            qualified="limits.capper"
        else:
            prefix=declaration
            qualified="capper"
        statements={
            "into": f"{wide} {form} core.narrow(all <= {cap},{limit}); {qualified}(a,b,c);",
            "returned": f"{qualified}(a,b,c); {form} core.require(all <= {cap},{error});",
            "through-relay": f"relay(a,b,c); {form} core.require(all <= {cap},{error});",
            "counterexample": f"{qualified}(a,b,c); {form} core.require(all >= {cap},{found});",
            "permuted": f"{qualified}(c,b,a); {form} core.require(all <= {cap},{error});",
            "actual-rejected": "",
        }[shape]
        if shape=="into":
            prefix+=f"{qualified}(5,6,7);\n"
        if shape=="through-relay":
            prefix+=f"unit({ty},{ty},{ty}) relay=fn(a,b,c) {{ {qualified}(a,b,c); }};\n"
        if shape=="actual-rejected":
            body=f"{qualified}({cap},1,2);\n"
        else:
            body=f"unit({ty},{ty},{ty}) consumer=fn(a,b,c) {{ {statements} }};\n"
        (root/"src/main.w").write_text("%%start\n"+prefix+body+"%%end")
        scopes=((),("--main-flow-only",),("--declared-package",))
        quotas=((),("--max-errors","2"),("--all-errors",))
        for scope, quota in product(scopes,quotas):
            result=subprocess.run([cli,"check",*scope,*quota],cwd=root,capture_output=True,timeout=20)
            expected=(0,b"",b"")
            if shape=="actual-rejected": expected=(193,b"",b"LIMIT")
            if shape=="counterexample" and scope!=("--main-flow-only",): expected=(192,b"",b"REAL")
            assert (result.returncode,result.stdout,result.stderr)==expected,(target,ty,layout,shape,scope,quota,result)
            checks+=1
print(f"{checks} exact sum facts in typed Unit call continuations, local and qualified")
