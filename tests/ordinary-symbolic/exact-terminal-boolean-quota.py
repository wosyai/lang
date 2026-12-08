# A typed terminal predicate has real call/return history.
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


with tempfile.TemporaryDirectory(prefix="dev3-terminal-bool") as stage:
    count=0
    for target,kind,shape,fold,refute in product(("native","wasm-wasip1"),("i8","i16","i64"),
            ("bound","direct"),("and","demorgan"),(False,True)):
        root=Path(stage)/str(count)
        (root/"src").mkdir(parents=True)
        (root/"wosy.toml").write_text(manifest.format(output=target))
        expression="small(value) && !tiny(value)" if fold=="and" else "!(tiny(value) || !small(value))"
        local="bool result=selected(value);" if shape=="bound" else ""
        condition="result" if shape=="bound" else "selected(value)"
        lower=3 if refute else 2
        program=f"""%%start
bool({kind}) small=fn(value) {{ if(value<4) {{true}} else {{false}} }};
bool({kind}) tiny=fn(value) {{ if(value<2) {{true}} else {{false}} }};
bool({kind}) selected=fn(value) {{ if({expression}) {{true}} else {{false}} }};
unit({kind}) inspect=fn(value) {{
    {local}
    if({condition}) {{
        core.require(value>={lower} && value<=3, {{.stdout="";.stderr="TERMINAL";.code=241;
            .files=[{{.path="value.json";.state=value;}}];}});
    }} else {{
        core.require(value<2 || value>=4, {{.stdout="";.stderr="OTHER";.code=242;.files=[];}});
    }};
}};
%%end"""
        file=root/"src/main.w"
        file.write_text(program)
        for scope,quota in product(((),("--main-flow-only",),("--declared-package",)),
                                    ((),("--max-errors","2"),("--all-errors",))):
            actual=subprocess.run([cli,"check",*scope,*quota],cwd=root,capture_output=True,timeout=15)
            fail=refute and scope!=("--main-flow-only",)
            expected=(241,b"",b"TERMINAL") if fail else (0,b"",b"")
            assert (actual.returncode,actual.stdout,actual.stderr)==expected,(target,kind,shape,fold,refute,scope,quota,actual)
            published=root/".wosy/outputs/check"
            files=list(published.glob("*.json"))
            assert [path.name for path in files]==(["value.json"] if fail else [])
            if fail:
                assert json.loads(files[0].read_text())=={"type":{"kind":kind},"value":2}
                files[0].unlink()
            count+=1
        if refute:
            # Two authored claims fail on different return lanes. Capped
            # selection must keep the same prefix and not write the second
            # claim's witness after the first path reaches its budget.
            file.write_text(program.replace("value<2 || value>=4","value==2")
                .replace('.stderr="OTHER";.code=242;.files=[];', '.stderr="OTHER";.code=242;.files=[{.path="other.json";.state=value;}];'))
            for scope,quota in product(((),("--main-flow-only",),("--declared-package",)),
                                        ((),("--max-errors","2"),("--all-errors",))):
                actual=subprocess.run([cli,"check",*scope,*quota],cwd=root,capture_output=True,timeout=15)
                include=scope!=("--main-flow-only",)
                longer=include and bool(quota)
                expected=(241,b"",b"TERMINALOTHER" if longer else b"TERMINAL") if include else (0,b"",b"")
                assert (actual.returncode,actual.stdout,actual.stderr)==expected,(target,kind,shape,fold,scope,quota,actual)
                published=root/".wosy/outputs/check"
                files={path.name for path in published.glob("*.json")}
                expected_files=({"value.json","other.json"} if longer else {"value.json"}) if include else set()
                assert files==expected_files,(target,kind,shape,fold,scope,quota,files)
                for path in published.glob("*.json"): path.unlink()
                count+=1
print(f"{count} exact terminal Boolean receipt checks cover both branches")
