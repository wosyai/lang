"""Authored binary self-use is not evidence without applicable strict descent."""
from itertools import product
from pathlib import Path
import subprocess,sys,tempfile
cli=Path(sys.argv[1]).resolve(strict=True)
manifest = """[package]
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
declarations="""%%start
u8(i8,u8) descend=fn(page,slot){
    if(page>0) {
        if(slot<3) {descend(page-1,slot+1)} else {descend(page-1,0)}
    } else {if(slot>1) {descend(0,slot-2)} else {7}}
};
proof rank for descend(p,s) -> (out)
    where (p >= 0 && p <= 4 && s <= 3) ensures (out == 7) decreases (p,s) {
    if(p>0) {
        if(s<3) {core.use(rank(p - 1,s + 1));} else {core.use(rank(p-1,0));}
    } else {if(s>1) {core.use(rank(0,s-2));} else {core.show(out == 7);}}
}
%%end"""
count=0
for target, case, scope, limit, prior in product(
    ("native","wasm-wasip1"), ("valid","not-strict","outside-where","interior-gap","empty-where"),
    ((),("--main-flow-only",),("--declared-package",)),((),("--max-errors","2"),("--all-errors",)),(False, True),
):
    p=declarations
    authored="core.use(rank(p - 1,s + 1))"
    assert p.count(authored)==1
    if case=="not-strict": p=p.replace(authored,"core.use(rank(p,s + 1))")
    if case=="outside-where": p=p.replace(authored,"core.use(rank(p - 1,4))")
    if case=="interior-gap":
        p=p.replace("slot<3","slot<6").replace("if(s<3)","if(s<6)").replace("s <= 3","s <= 6 && s != 3")
    if case=="empty-where": p=p.replace("p >= 0 && p <= 4","p >= 5 && p <= 4").replace("out == 7","out == 8")
    if prior:
        p=p.replace("%%end",'core.require(false, {.stdout="PREFIX";.stderr="";.code=117;.files=[];});\n%%end')
    with tempfile.TemporaryDirectory(prefix="dev3-named-proof-step-") as temp:
        root=Path(temp)
        (root/"src").mkdir()
        (root/"src/main.w").write_text(p)
        (root/"wosy.toml").write_text(manifest.format(output=target))
        result=subprocess.run([cli,"check",*scope,*limit],cwd=root,capture_output=True,timeout=20)
        fail=case in ("not-strict","outside-where","interior-gap") and scope!=("--main-flow-only",)
        stdout = b"PREFIX" if prior else b""
        code = 117 if prior else int(fail)
        assert (result.returncode,result.stdout)==(code,stdout),(target,case,scope,limit,prior,result)
        if fail and (not prior or limit):
            assert b"proof obligation failed" in result.stderr and b"symbolic call entry: p =" in result.stderr
            expected=b"strict descent" if case=="not-strict" else b"where condition"
            assert expected in result.stderr and b"return with a counterexample" not in result.stderr
            if case=="interior-gap": assert b"s = 2" in result.stderr
            assert b"core.use" in result.stderr and b"proof declaration" in result.stderr
        else:
            assert result.stderr==b""
        assert not list(root.rglob("artifact-manifest.json"))
        count += 1
print(f"{count} binary proof steps distinguish non-descent, domain refutation and absence of an applicable call")
