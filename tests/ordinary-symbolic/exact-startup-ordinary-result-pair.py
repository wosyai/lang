"""A real ordinary call installs its paired typed outputs before the next check."""
from pathlib import Path
import subprocess
import sys
import tempfile

cli = Path(sys.argv[1]).resolve(strict=True)
manifest = '''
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

def reject(code, label, paths=""):
    return f'{{ .stdout = ""; .stderr = "{label}"; .code = {code}; .files = [{paths}]; }}'

witness = ', '.join(f'{{ .path = "{var}.json"; .state = {var}; }}' for var in ("first", "second"))
program = f"""%%start
    (i8, i8)(i8) samples = fn(input) {{ FIRST, SECOND }};
    i8 tracked = 3;
    i8 first, i8 second = samples(tracked);
    core.require(first == FIRST_EXPECT && second == SECOND_EXPECT, {reject(194, "LOST-PAIR")});
    core.require(first < 0, {reject(195, "PAIR", witness)});
%%end"""
count = 0
with tempfile.TemporaryDirectory(prefix="dev3-ordinary-pair-initializer-") as directory:
    root = Path(directory)
    (root / "src").mkdir()
    source = root / "src/main.w"
    outputs = root / ".wosy/outputs/check"
    for target in ("native", "wasm-wasip1"):
        (root / "wosy.toml").write_text(manifest.format(output=target), encoding="utf-8")
        for first, second, x, y in (("input", "input", 3, 3), ("input", "7", 3, 7), ("7", "input", 7, 3)):
            case = program.replace("FIRST_EXPECT", str(x)).replace("SECOND_EXPECT", str(y))
            source.write_text(case.replace("FIRST", first).replace("SECOND", second), encoding="utf-8")
            for scope in ((), ("--main-flow-only",), ("--declared-package",), ("--dependencies",)):
                for quota in ((), ("--max-errors", "2"), ("--all-errors",)):
                    proc = subprocess.run([cli, "check", *scope, *quota], cwd=root, capture_output=True, timeout=20)
                    files = {name: f'{{"type":{{"kind":"i8"}},"value":{value}}}\n'.encode()
                             for name, value in (("first.json", x), ("second.json", y))}
                    got = {p.name: p.read_bytes() for p in outputs.glob("*.json")}
                    assert (proc.returncode, proc.stdout, proc.stderr, got) == (195, b"", b"PAIR", files), (
                        target, first, second, scope, quota, proc, got
                    )
                    for p in outputs.glob("*.json"):
                        p.unlink()
                    count += 1
print(f"{count} exact ordinary result pair startup tests passed")
