"""Check the source declaration of an unknown ABI result without loading a host."""
from pathlib import Path
import subprocess
import sys
import tempfile

from check_main_flow import MANIFEST

CASES = (
    ('i32 n=device.read();', 'core.require(n<=2147483647, OUT);', 0, b""),
    ('u8 n=device.read_u8(4);', 'core.require(n>=0, OUT); core.require(n<=255, OUT);', 0, b""),
    ('u8 n=device.read_u8(4);', 'core.require(n==4, OUT);', 66, b"abstract host failure"),
    ('i32 n=device.read();', 'core.require(n==4, OUT);', 66, b"abstract host failure"),
    ('i32 n=device.read();', 'core.narrow(n>=4, NARROW); core.require(n>=4, OUT);', 0, b""),
    ('i32 n=device.read();', 'core.narrow(4<=n, NARROW); core.require(n==4, OUT);', 66, b"abstract host failure"),
    ('i32 n=device.read();', 'core.narrow(n>2147483647, NARROW); core.require(false, OUT);', 67, b"abstract host narrow"),
    ('i32 n=device.read(); i32 m=device.read();',
     'core.narrow(n==4, NARROW); core.require(n==4, OUT); core.require(m==4, OUT);', 66, b"abstract host failure"),
)


def main():
    binary = Path(sys.argv[1]).resolve(strict=True)
    template = (MANIFEST.replace('name = "app"', 'name = "app"\nsource_root = "src"')
                .replace('root = "main.w"', 'root = "src/main.w"')
                .replace('output = "native"', 'output = "wasm-wasip1"'))
    template += '\n[targets.app.ffi]\nallow_extern = [{ package = "src", namespaces = ["host"] }]\n'
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        src = root / "src"
        src.mkdir()
        (root / "wosy.toml").write_text(template)
        for binding, body, code, stderr in CASES:
            body = body.replace("OUT", '{.stdout="";.stderr="abstract host failure";.code=66;.files=[];}')
            body = body.replace("NARROW", '{.stdout="";.stderr="abstract host narrow";.code=67;.files=[];}')
            source = f'%%start\ndevice=extern wasm "host" {{i32() read; u8(u8) read_u8;}};\n{binding}\n{body}\n%%end'
            (src / "main.w").write_text(source)
            for scope in ((), ("--main-flow-only",)):
                for flags in ((), ("--max-errors", "2"), ("--all-errors",)):
                    result = subprocess.run([binary, "check", *scope, *flags], cwd=root,
                                            capture_output=True, timeout=15)
                    assert (result.returncode, result.stdout, result.stderr) == (code, b"", stderr), (
                        binding, body, scope, flags, result)
                    assert {entry.name for entry in root.iterdir()} == {"src", "wosy.toml"}


if __name__ == "__main__":
    main()
