"""Check metadata-only array rebinding, preserving original length facts."""
from itertools import product
from pathlib import Path
import subprocess
import sys
import tempfile

cli=Path(sys.argv[1]).resolve(strict=True)
manifest=Path(__file__).with_name("exact-local-array-cells-quota.py").read_text().split('manifest = """',1)[1].split('"""',1)[0]

def out(code,text,state=""):
    files='[{.path="length.json";.state='+state+';}]' if state else "[]"
    return '{.stdout="";.stderr="'+text+'";.code='+str(code)+';.files='+files+';}'

for target,replacement,refute,entry,scope,quota in product(
    ("native","wasm-wasip1"),("1","next"),(False,True),("","inspect(5,1);"),
    ((),("--main-flow-only",),("--declared-package",)),((),("--max-errors","2"),("--all-errors",)),
):
    fails=refute and (entry or scope!=("--main-flow-only",))
    with tempfile.TemporaryDirectory(prefix="dev3-rebound-array-extent-") as t:
        root=Path(t);(root/"src").mkdir()
        (root/"wosy.toml").write_text(manifest.format(output=target))
        (root/"src/main.w").write_text(f"""%%start
            unit(u64,u64) inspect=fn(length,next) {{
                core.narrow(length>=5,{out(70,"ORIGINAL")});
                core.narrow(next<=1,{out(71,"NEXT")});
                u8 backing=3;
                u8[length] table;
                u8[length] retained;
                u64 before=core.array_len(&table);
                unsafe {{core.rebind(&table,&?backing,{replacement});}};
                u64 after=core.array_len(&table);
                u64 other=core.array_len(&retained);
                core.require(other==length,{out(74,"OTHER")});
                core.require(before==length,{out(75,"BEFORE")});
                core.require(after=={replacement},{out(76,"AFTER")});
                core.require({"after==before" if refute else "after<before"},{out(79,"LENGTH","after")});
            }};
            {entry}
        %%end""")
        actual=subprocess.run([cli,"check",*scope,*quota],cwd=root,capture_output=True,timeout=20)
        expected=(79,b"",b"LENGTH") if fails else (0,b"",b"")
        assert (actual.returncode,actual.stdout,actual.stderr)==expected,(target,replacement,refute,entry,scope,quota,actual)
        files=list(root.rglob("length.json")); assert len(files)==int(bool(fails))
        if fails:
            wit=files[0].read_bytes()
            if replacement=="1" or entry:
                assert wit==b'{"type":{"kind":"u64"},"value":1}\n',wit
            else:
                assert b'"kind":"u64"' in wit and b'"minimum":0' in wit and b'"maximum":1' in wit,wit
print("144 ordinary Check rebind cases preserve the old observed length and update only the selected instance")
