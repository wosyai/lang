"""Check short-circuit authored startup and dependent callable diagnostics."""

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
i8(i8) transform = fn(n) {
    if (n >= 0) { if (n <= 4) { 4 - n } else { -9 } } else { -9 }
};
unit(i8,i8) prune = fn(n, mapped) {
    if (n >= 0) {
        if (n <= 4) {
            core.narrow(mapped == 1 || mapped == 3, { .stdout = ""; .stderr = "CUT"; .code = 43; .files = []; });
            core.require(n == 1 || n == 3, { .stdout = ""; .stderr = "CHILD"; .code = 44; .files = []; });
        };
    };
};
unit(i8) unused = fn(input) {
    i8 value = transform(input);
    prune(input, value);
    if (input >= 0) {
        if (input <= 4) {
            core.require(value == 1 || value == 3, { .stdout = ""; .stderr = "PARENT"; .code = 42; .files = []; });
        };
    };
};
prune(1,3);
%%end'''
STARTUP_ONLY = PROGRAM[:PROGRAM.index("unit(i8) unused")] + "prune(1,3);\n%%end"
CASES = (
    ('reached-narrow-and-require-pass', STARTUP_ONLY, (0, '')),
    ('reached-narrow-fails-exactly-once', STARTUP_ONLY.replace('prune(1,3);', 'prune(1,2);'), (43, 'CUT')),
    ('reached-require-fails-exactly-once', STARTUP_ONLY.replace('prune(1,3);', 'prune(2,3);'), (44, 'CHILD')),
    ('correlated-caller-passes', PROGRAM, (0, '')),
    ('correlated-caller-witness', PROGRAM.replace('core.require(n == 1 || n == 3', 'core.require(n == 1'), (44, 'CHILD')),
)

for output in ('native', 'wasm-wasip1'):
    with tempfile.TemporaryDirectory(prefix='wosy-startup-disjunction-') as directory:
        root = Path(directory)
        (root / 'src').mkdir()
        (root / 'wosy.toml').write_text(MANIFEST.format(output=output), encoding='utf-8')
        for name, source, (code, diagnostic) in CASES:
            (root / 'src/main.w').write_text(source, encoding='utf-8')
            for scope in ('--main-flow-only', '--declared-package'):
                for flags in ([], ['--all-errors']):
                    expected = (0, '') if scope == '--main-flow-only' and name == 'correlated-caller-witness' else (code, diagnostic)
                    result = subprocess.run([CLI, 'check', scope, *flags], cwd=root,
                                            capture_output=True, text=True, timeout=15)
                    assert (result.returncode, result.stderr) == expected and not result.stdout, (
                        output, name, scope, flags, expected, result)
                    assert not (root / '.wosy/artifacts').exists(), 'Check must not build'
                    print('PASS', output, name, scope, flags, flush=True)
