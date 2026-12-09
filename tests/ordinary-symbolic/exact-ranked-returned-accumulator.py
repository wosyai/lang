"""Exact returned recurrence accumulators keep signed lanes and correlated arguments."""
from itertools import product
from pathlib import Path
import json
import sys
import subprocess
import tempfile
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
law='{.stdout="";.stderr="RANK-LAW";.code=114;.files=[];}'
out='{.stdout="";.stderr="RANK-RESULT";.code=115;.files=[{.path="returned.json";.state=returned;}];}'
count=0
scenarios=(
    ("negative",-3,-1,-2,"n,m,seed","seed+n*2",16),
    ("positive",1,3,2,"n,m,seed","seed+n*2-m",14),
    ("mixed-minus",-3,3,-2,"n,m,seed",None,16),
    ("mixed-plus",-3,3,2,"n,m,seed",None,14),
    ("same-actual-ranks",1,3,2,"n,n,seed","seed+n",13),
    ("same-actual-seed",1,3,2,"n,m,n","n*3-m",7),
)
for target, scenario, active, bad, scope, quota in product(
    ("native","wasm-wasip1"), scenarios, (False,True), (False,True),
    ((),("--main-flow-only",),("--declared-package",)), ((),("--max-errors","2"),("--all-errors",)),
):
    name, second_lower,second_upper,second_pick,actual_arguments,expected_formula,expected=scenario
    def check_formula(formula):
        return f"i16 expected={formula}; core.require(returned==expected,{law});"
    proof=(check_formula(expected_formula) if expected_formula else
        f"if(m>0){{{check_formula('seed+n*2-m')}}}else{{{check_formula('seed+n*2')}}};")
    case = "!=" if bad else "=="
    call = f"inspect(3,{second_pick},10);" if active else ""
    program=f"""%%start
i16(i16,i16,i16) accumulate=fn(n,m,seed){{
    if(n>0){{accumulate(n-1,m,seed+2)}}
    else{{if(m>0){{accumulate(n,m-1,seed-1)}}else{{seed}}}}
}};
unit(i16,i16,i16) inspect=fn(n,m,seed){{
    if(n>=1 && n<=4 && m>={second_lower} && m<={second_upper} && seed>=10 && seed<=20){{
        i16 returned=accumulate({actual_arguments});
        {proof}
        if(n==3 && m=={second_pick} && seed==10){{
            core.require(returned {case} {expected},{out});
        }};
    }};
}};
{call}
%%end"""
    with tempfile.TemporaryDirectory(prefix="dev3-ranked-accumulator-") as temp:
        project=Path(temp)
        (project/"src").mkdir()
        (project/"src/main.w").write_text(program)
        (project/"wosy.toml").write_text(manifest.format(output=target))
        result=subprocess.run([cli,"check",*scope,*quota],cwd=project,capture_output=True,timeout=30)
        fail=bad and (active or scope!=("--main-flow-only",))
        want=(115,b"",b"RANK-RESULT") if fail else (0,b"",b"")
        assert (result.returncode,result.stdout,result.stderr)==want,(target,name,active,bad,scope,quota,result)
        witness=project/".wosy/outputs/check/returned.json"
        assert witness.is_file()==fail
        if fail:
            assert json.loads(witness.read_text())=={"type":{"kind":"i16"},"value":expected}
        assert not list(project.rglob("artifact-manifest.json"))
        count+=1
print(f"{count} actual and independent accumulator returns retain the original typed formula")
