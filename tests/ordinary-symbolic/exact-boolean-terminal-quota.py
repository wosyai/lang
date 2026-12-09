"""A quota must not change the typed ordinary Boolean call path."""
from itertools import product
from pathlib import Path
import subprocess
import tempfile
import sys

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

def report(label, code):
    return f'{{.stdout="";.stderr="{label}";.code={code};.files=[];}}'

def programs():
    pair=f"""bool(bool,i8) allowed=fn(enabled,number){{
        if(enabled){{if(number>2){{true}}else{{false}}}}else{{false}}
    }};
    unit(bool,i8) inspect=fn(enabled,number){{
        if(allowed(enabled,number)){{
            core.require(enabled && number>2,{report("PAIR",140)});
        }}else{{
            if(enabled){{core.require(number<=2,{report("WRONG",139)});}};
        }};
    }};"""
    compound=f"""bool(i8) first=fn(entry){{if(entry<4){{true}}else{{false}}}};
    bool(i8) second=fn(entry){{if(entry<2){{true}}else{{false}}}};
    bool(i8) selected=fn(entry){{
        if(first(entry) && !second(entry)){{true}}else{{false}}
    }};
    unit(i8) inspect=fn(entry){{
        bool result=selected(entry);
        if(result){{core.require(entry>=2 && entry<=3,{report("COMPOUND",142)});}};
    }};"""
    alias=f"""bool(bool) echo=fn(flag){{flag}};
    unit(bool) inspect=fn(flag){{
        if(echo(flag)){{core.require(flag,{report("ALIAS",143)});}}
        else{{core.require(!flag,{report("WRONG",139)});}};
    }};"""
    return (("pair",pair,"enabled && number>2","enabled && number>3","true,3",140,b"PAIR"),
            ("terminal",compound,"entry>=2 && entry<=3","entry>=3 && entry<=3","2",142,b"COMPOUND"),
            ("alias",alias,"require(flag,","require(!flag,","true",143,b"ALIAS"))

count=0
for item,target,bad,active,scope,quota in product(programs(),
    ("native","wasm-wasip1"),(False,True),(False,True),
    ((),("--main-flow-only",),("--declared-package",)),((),("--max-errors","2"),("--all-errors",)),
):
    name, program, correct, incorrect, args, code, label = item
    if bad:
        assert program.count(correct)==1
        program=program.replace(correct,incorrect)
    reached=f"inspect({args});" if active else ""
    with tempfile.TemporaryDirectory(prefix="dev3-bool-quota-conformance-") as temp:
        project=Path(temp)
        (project/"src").mkdir()
        (project/"src/main.w").write_text(f"%%start\n{program}\n{reached}\n%%end")
        (project/"wosy.toml").write_text(manifest.format(output=target))
        r=subprocess.run([cli,"check",*scope,*quota],cwd=project,capture_output=True,timeout=30)
        fails=bad and (active or scope!=("--main-flow-only",))
        expected=(code,b"",label) if fails else (0,b"",b"")
        assert (r.returncode,r.stdout,r.stderr)==expected,(name,target,bad,active,scope,quota,r)
        assert not list(project.rglob("artifact-manifest.json"))
        count+=1
print(f"{count} real and independent Boolean producer checks retain quota and scope parity")
