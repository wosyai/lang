"""Check short-circuit authored diagnostics at the exact startup boundary."""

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
unit(i8,i8) prune = fn(n, mapped) {
    if (n >= 0) {
        if (n <= 4) {
            core.narrow(mapped == 1 || mapped == 3, { .stdout = ""; .stderr = "CUT"; .code = 43; .files = []; });
            core.require(n == 1 || n == 3, { .stdout = ""; .stderr = "CHILD"; .code = 44; .files = []; });
        };
    };
};
prune(1,3);
%%end'''
CASES = (
    ('reached-narrow-and-require-pass', PROGRAM, (0, '')),
    ('reached-narrow-fails-exactly-once', PROGRAM.replace('prune(1,3);', 'prune(1,2);'), (43, 'CUT')),
    ('reached-require-fails-exactly-once', PROGRAM.replace('prune(1,3);', 'prune(2,3);'), (44, 'CHILD')),
)

for output in ('native', 'wasm-wasip1'):
    with tempfile.TemporaryDirectory(prefix='wosy-startup-disjunction-') as directory:
        root = Path(directory)
        (root / 'src').mkdir()
        (root / 'wosy.toml').write_text(MANIFEST.format(output=output), encoding='utf-8')
        for name, source, (code, diagnostic) in CASES:
            (root / 'src/main.w').write_text(source, encoding='utf-8')
            for flags in ([], ['--all-errors']):
                result = subprocess.run([CLI, 'check', '--main-flow-only', *flags], cwd=root,
                                        capture_output=True, text=True, timeout=15)
                assert (result.returncode, result.stderr) == (code, diagnostic) and not result.stdout, (
                    output, name, flags, (code, diagnostic), result)
                assert not (root / '.wosy/artifacts').exists(), 'Check must not build'
                print('PASS', output, name, flags, flush=True)
