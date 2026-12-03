"""A real ordinary call must not lose or invent facts about its ABI input."""
from pathlib import Path
import subprocess
import sys
import tempfile

from check_main_flow import MANIFEST

OUTPUT = '{.stdout="";.stderr="propagated host counterexample";.code=66;.files=[];}'
NARROW = '{.stdout="";.stderr="empty narrowed input";.code=67;.files=[];}'
WIDTH_GUARDS = "core.narrow(raw>=0,NARROW); core.narrow(raw<=5,NARROW);"

CASES = (
    ("i32 result=relay(raw);", "core.require(result<=2147483647,OUT);", 0),
    ("i32 result=relay(raw);", "core.require(result==4,OUT);", 66),
    ("i32 result=relay(raw);", "core.narrow(result==4,NARROW); core.require(raw==4,OUT);", 0),
    (WIDTH_GUARDS+"i32 result=lib.bump(raw);", "core.require(result>=1,OUT); core.require(result<=6,OUT);", 0),
    (WIDTH_GUARDS+"i32 result=lib.bump(raw);", "core.narrow(result==4,NARROW); core.require(raw==3,OUT);", 0),
    (WIDTH_GUARDS+"i32 result=lib.bump(raw);", "core.narrow(result==4,NARROW); core.require(raw==4,OUT);", 66),
    (WIDTH_GUARDS+"i32 step=lib.bump(raw); i32 result=lib.bump(step);",
     "core.narrow(result==5,NARROW); core.require(raw==3,OUT);", 0),
    ("i32 other=device.read(); i32 result=relay(raw);",
     "core.narrow(result==4,NARROW); core.require(raw==4,OUT); core.require(other==4,OUT);", 66),
)


def main():
    binary = Path(sys.argv[1]).resolve(strict=True)
    manifest = (MANIFEST.replace('name = "app"', 'name = "app"\nsource_root = "src"')
                .replace('root = "main.w"', 'root = "src/main.w"')
                .replace('output = "native"', 'output = "wasm-wasip1"'))
    manifest += '\n[targets.app.ffi]\nallow_extern = [{ package = "src", namespaces = ["host"] }]\n'
    with tempfile.TemporaryDirectory() as temp:
        root = Path(temp)
        (root / "wosy.toml").write_text(manifest)
        src = root / "src"
        src.mkdir()
        (src / "library.w").write_text("%%start i32(i32) bump=fn(value){value+1}; %%end")
        for caller, predicate, code in CASES:
            (src / "main.w").write_text(f'''%%start
lib=namespace app "library.w";
device=extern wasm "host" {{i32() read;}};
i32(i32) relay=fn(value){{value}};
i32 raw=device.read();
{(caller + predicate).replace("OUT", OUTPUT).replace("NARROW", NARROW)}
%%end''')
            for scope in ((), ("--main-flow-only",)):
                for budget in ((), ("--max-errors", "2"), ("--all-errors",)):
                    result = subprocess.run([binary, "check", *scope, *budget], cwd=root,
                                            capture_output=True, timeout=15)
                    expected = (code, b"", b"propagated host counterexample" if code else b"")
                    assert (result.returncode, result.stdout, result.stderr) == expected, (
                        caller, predicate, scope, budget, result)
                    assert {entry.name for entry in root.iterdir()} == {"src", "wosy.toml"}


if __name__ == "__main__":
    main()
