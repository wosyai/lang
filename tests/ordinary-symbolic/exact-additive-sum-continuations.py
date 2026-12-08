"""Keep a wide additive constraint across ordinary subsequent source decisions."""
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




cap=1<<45
with tempfile.TemporaryDirectory(prefix="dev3-exact-sum-regions") as directory:
    root=Path(directory)
    (root/"src").mkdir()
    checks=0
    shapes=("inequality","precise-term","neq-branch","branch","disjoint","nonempty-to-empty","reflected-scale")
    for target, ty, shape in product(("native","wasm-wasip1"),("i64","u64","i128","u128"),shapes):
        if shape=="reflected-scale" and ty.startswith("u"): continue
        (root/"wosy.toml").write_text(manifest.format(output=target))
        bad=report(219,"IMPOSSIBLE")
        selected=("a","b","c","total")
        witness=",".join(f'{{ .path = "{name}.json"; .state = {name}; }}' for name in selected)
        excluded=report(218,"PRUNED").replace(".files = []",f".files = [{witness}]")
        names=("a","b","c","d","e","f") if shape=="disjoint" else ("a","b","c")
        domain="".join(f"core.narrow({name} >= 0, {bad}); core.narrow({name} <= {cap}, {bad});" for name in names)
        extra = {
            "inequality": f"core.narrow(total <= {cap}, {bad}); core.require(total <= {cap}, {bad});",
            "precise-term": f"""core.narrow(total <= {cap}, {bad}); core.narrow(a >= {cap}, {bad});
                    core.require(b == 0 && c == 0, {bad}); core.require(total == {cap}, {bad});""",
            "neq-branch": f"""core.narrow(total != {cap}, {bad}); if (total == {cap}) {{ core.require(false, {bad}); }};""",
            "branch": f"""if (total < {cap}) {{ core.require(total < {cap}, {bad}); }}
                           else {{ core.require(total >= {cap}, {bad}); }};""",
            "disjoint": f"""{ty} second_partial = d + e; {ty} second = second_partial + f;
                           core.narrow(total <= {cap}, {bad}); core.narrow(second >= {2*cap}, {bad});
                           core.require(total <= {cap} && second >= {2*cap}, {bad});""",
            "nonempty-to-empty": f"""core.narrow(total <= {cap}, {bad}); core.narrow(a >= {cap}, {bad});
                  core.narrow(b > 0, {excluded}); core.require(false, {bad});""",
            "reflected-scale": f"""{ty} negated = total * -2; core.narrow(negated > {-2*cap+1}, {bad});
                           core.require(total < {cap}, {bad});""",
        }[shape]
        formals=",".join(names)
        signature=",".join([ty]*len(names))
        (root/"src/main.w").write_text(f"""%%start
unit({signature}) inspect = fn({formals}) {{
    {domain}
    {ty} subtotal = a + b;
    {ty} total = subtotal + c;
    {extra}
}};
%%end""")
        scopes=((),("--main-flow-only",),("--declared-package",))
        quotas=((),("--max-errors","2"),("--all-errors",))
        for scope, quota in product(scopes,quotas):
            result=subprocess.run([cli,"check",*scope,*quota],cwd=root,capture_output=True,timeout=20)
            expected=(218,b"",b"PRUNED") if shape=="nonempty-to-empty" and scope!=("--main-flow-only",) else (0,b"",b"")
            assert (result.returncode,result.stdout,result.stderr)==expected,(target,ty,shape,scope,quota,result)
            location=root/".wosy/outputs/check"
            files={f.stem:json.loads(f.read_text()) for f in location.glob("*.json")}
            if expected[0] == 218:
                assert files=={name:{"type":{"kind":ty},"value":cap if name in ("a","total") else 0}
                               for name in selected}, files
            else:
                assert not files, files
            for f in location.glob("*.json"): f.unlink()
            checks+=1
print(f"{checks} exact signed-sum continuation, disjoint-product, and impossible-branch checks")
