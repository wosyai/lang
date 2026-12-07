"""Qualify a reached two-formal Narrow without projecting away either input."""

import subprocess
import sys
import tempfile
from pathlib import Path

CLI = Path(sys.argv[1]).resolve(strict=True)
MANIFEST = '''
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
default_profile = "dev"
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
PROGRAM = '''%%start
unit(i8,i8) clip = fn(left, right) {
    core.narrow(left < right, { .stdout = ""; .stderr = "RELATIVE"; .code = 63; .files = []; });
    core.require(left < right, { .stdout = ""; .stderr = "LOST"; .code = 64; .files = []; });
};
clip(LEFT, RIGHT);
%%end'''
CASES = (
    ('positive-different', -3, -2, 0, ''),
    ('negative-reversed', -2, -3, 63, 'RELATIVE'),
    ('negative-equal', 2, 2, 63, 'RELATIVE'),
)

for output in ('native', 'wasm-wasip1'):
    with tempfile.TemporaryDirectory(prefix='wosy-startup-relative-narrow-') as directory:
        root = Path(directory)
        (root / 'src').mkdir()
        (root / 'wosy.toml').write_text(MANIFEST.format(output=output), encoding='utf-8')
        for name, left, right, code, diagnostic in CASES:
            source = PROGRAM.replace('LEFT', str(left)).replace('RIGHT', str(right))
            (root / 'src/main.w').write_text(source, encoding='utf-8')
            for scope in ('--main-flow-only', '--declared-package'):
                for flags in ([], ['--all-errors']):
                    result = subprocess.run([CLI, 'check', scope, *flags], cwd=root,
                                            capture_output=True, text=True, timeout=15)
                    assert (result.returncode, result.stderr) == (code, diagnostic) and not result.stdout, (
                        output, name, scope, flags, (code, diagnostic), result)
                    assert not (root / '.wosy/artifacts').exists(), 'Check must not build'
                    print('PASS', output, name, scope, flags, flush=True)
