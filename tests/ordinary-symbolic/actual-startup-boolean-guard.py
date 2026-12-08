"""Check actual startup short-circuit guards without evaluating an unvisited child."""

from pathlib import Path
import subprocess
import sys
import tempfile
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
def bounds(axis, low, high):
    return (f'core.narrow({axis} >= {low}, {report(64,"RANGE")});\n'
            f'core.narrow({axis} <= {high}, {report(64,"RANGE")});')

guard_dead = f"""%%start
    bool(i8) observed = fn(entry) {{
        core.require(entry == 0, {report(136,"REACHED-CALLEE")});
        true
    }};
    unit() startup = fn {{
        bool result = observed(0);
        core.require(result, {report(137,"STARTUP-CALLEE")});
    }};
    unit(i8) check = fn(entry) {{
        {bounds("entry",0,4)}
        if (entry > 4 && observed(entry)) {{ core.require(entry <= 4, {report(138,"GUARD-AND")}); }};
        if (entry <= 4 || observed(entry)) {{ core.require(entry <= 4, {report(139,"GUARD-OR")}); }};
    }};
    startup();
    %%end"""

def test():
    alternatives = (
        ("startup-unreached-rhs", guard_dead.replace("startup();", "startup();\ncheck(4);"), 0),
        ("startup-reached-rhs", guard_dead.replace("startup();", "startup();\ncheck(4);").replace("entry > 4 &&","entry >= 4 &&"),136),
    )
    exact = guard_dead.replace("startup();", "startup();\ncheck(4);")
    alternatives += (
        ("startup-reached-or-rhs", exact.replace("entry <= 4 || observed(entry)", "entry < 4 || observed(entry)"), 136),
        ("startup-negated-or-skips-evaluation", exact.replace("if (entry <= 4 || observed(entry))", "if (!(entry <= 4 || observed(entry)))"), 0),
    )
    with tempfile.TemporaryDirectory(prefix="dev3-bool-guard-") as path:
        root=Path(path)
        (root/"src").mkdir()
        for target in ("native","wasm-wasip1"):
            (root/"wosy.toml").write_text(manifest.format(output=target))
            for scope in ("--main-flow-only","--declared-package"):
                for case, source, expected_code in alternatives:
                    (root/"src/main.w").write_text(source)
                    for quota in ((), ("--all-errors",)):
                        result=subprocess.run([cli,"check",scope,*quota],cwd=root,capture_output=True,timeout=20)
                        expected = (expected_code, b"REACHED-CALLEE" if expected_code else b"")
                        print(target, scope, quota, case, result.returncode, expected_code, result.stderr, flush=True)
                        assert (result.returncode, result.stderr) == expected and not result.stdout, result
                        assert {str(p.relative_to(root)) for p in root.rglob("*")} == {
                            'src', 'src/main.w', 'wosy.toml',
                        }
if __name__=="__main__": test()
