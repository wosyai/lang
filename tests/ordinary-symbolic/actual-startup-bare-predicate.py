"""A prepared pure Boolean predicate does not model a real startup call."""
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
bool(i8) admitted = fn(entry) { if (entry < 4) { true } else { false } };
unit(i8) check = fn(entry) {
    core.KIND(admitted(entry), { .stdout = ""; .stderr = "PREDICATE"; .code = 145; .files = []; });
    core.require(entry <= 3, { .stdout = ""; .stderr = "CONTINUED"; .code = 146; .files = []; });
};
check(ENTRY);
%%end'''
CASES = (
    ('narrow-pass', 'narrow', '3', (0, ''), (0, '')),
    ('narrow-failure-removes-continuation', 'narrow', '5', (145, 'PREDICATE'), (145, 'PREDICATE')),
    ('require-pass', 'require', '3', (0, ''), (0, '')),
    ('require-failure-keeps-continuation', 'require', '5', (145, 'PREDICATE'), (145, 'PREDICATECONTINUED')),
)
for output in ('native', 'wasm-wasip1'):
    with tempfile.TemporaryDirectory(prefix='dev3-actual-bare-predicate-') as directory:
        root = Path(directory)
        (root / 'src').mkdir()
        (root / 'wosy.toml').write_text(MANIFEST.format(output=output), encoding='utf-8')
        for name, kind, entry, default, all_errors in CASES:
            (root / 'src/main.w').write_text(PROGRAM.replace('KIND', kind).replace('ENTRY', entry), encoding='utf-8')
            for scope in ('--main-flow-only', '--declared-package'):
                for flags, expected in (([], default), (['--all-errors'], all_errors)):
                    result = subprocess.run([CLI, 'check', scope, *flags], cwd=root, capture_output=True,
                                            text=True, timeout=15)
                    actual = (result.returncode, result.stderr)
                    print(output, name, scope, flags, expected, actual, flush=True)
                    assert actual == expected and not result.stdout, (name, output, scope, flags, result)
                    assert {str(path.relative_to(root)) for path in root.rglob('*')} == {
                        'src', 'src/main.w', 'wosy.toml',
                    }, "Check must not build"
