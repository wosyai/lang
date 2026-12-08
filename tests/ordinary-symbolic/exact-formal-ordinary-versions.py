"""Check retains original formal values in ordinary arithmetic without any allocations."""
from itertools import product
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


import json
outside='{.stdout="";.stderr="OUTSIDE";.code=236;.files=[];}'
invalid='{.stdout="";.stderr="INVALID";.code=237;.files=[];}'
witness='{.stdout="";.stderr="ENTRY";.code=238;.files=[{.path="entry.json";.state=entry;},{.path="current.json";.state=a;},{.path="extent.json";.state=extent;}];}'
with tempfile.TemporaryDirectory(prefix="dev3-formal-ordinary-versions") as unique:
    checks=0
    for target,reached,layout,need_witness in product(("native","wasm-wasip1"),(False,True),("early","late"),(False,True)):
        root=Path(unique)/str(checks)
        (root/"src").mkdir(parents=True)
        (root/"wosy.toml").write_text(manifest.format(output=target))
        caps="".join(f"core.narrow({v}<=16,{outside});" for v in "abc")
        saved="u64 entry=a;u64 total=entry+(b+c);"
        expression="total" if layout=="late" else "a+(b+c)"
        build=f"core.narrow(total>=1,{outside});core.narrow(total<=16,{outside});u64 observed={expression};a=30;u64 current_sum=a+(b+c);a=12;u64 extent=observed;"
        compare=f"core.require(a==12 && extent==total,{invalid});core.require(current_sum>=30,{invalid});"
        if need_witness: compare+=f"core.require(extent>=10,{witness});"
        main=f"unit(u64,u64,u64) audit=fn(a,b,c) {{{caps}{saved}{build}{compare}}};"
        if reached: main+="audit(2,3,1);"
        (root/"src/main.w").write_text("%%start\n"+main+"\n%%end")
        for scope,quota in product(((),("--main-flow-only",),("--declared-package",)),((),("--max-errors","2"),("--all-errors",))):
            result=subprocess.run([cli,"check",*scope,*quota],cwd=root,capture_output=True,timeout=20)
            refuted=need_witness and (reached or scope!=("--main-flow-only",))
            assert (result.returncode,result.stdout,result.stderr)==((238,b"",b"ENTRY") if refuted else (0,b"",b"")),(target,reached,layout,scope,quota,result)
            outputs=root/".wosy/outputs/check"
            data={x.stem:json.loads(x.read_text()) for x in outputs.glob("*.json")}
            if refuted:
                assert set(data)=={"entry","current","extent"} and all(x["type"]=={"kind":"u64"} for x in data.values()),data
                assert data["current"]["value"]==12,data
                if reached:
                    assert data["entry"]["value"]==2 and data["extent"]["value"]==6,data
                else:
                    before,observed=(data[k]["value"] for k in ("entry","extent"))
                    assert 0<=before<=observed<10,data
            else:
                assert not data,data
            for item in outputs.glob("*.json"): item.unlink()
            checks+=1
print(f"{checks} ordinary arithmetic checks retain original and current formal values")
