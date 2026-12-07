"""Closure order for uncalled and exactly called Boolean leaves."""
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
LEAF = '''%%start
bool(i8) ready = fn(entry) {
    core.require(entry == 0, { .stdout = ""; .stderr = "CHILD"; .code = 134; .files = []; });
    true
};
unit(i8) check = fn(entry) {
    bool result = ready(entry);
    core.require(result, { .stdout = ""; .stderr = "PARENT"; .code = 135; .files = []; });
};
STARTUP
%%end'''
DORMANT = LEAF[:LEAF.index('unit(i8) check')] + '%%end'
CASES = (
    ('dormant-leaf', DORMANT, (0, ''), (134, 'CHILD')),
    ('dormant-proved-leaf', DORMANT.replace('entry == 0', 'entry >= -128'), (0, ''), (0, '')),
    ('startup-leaf-correct', LEAF.replace('STARTUP', 'check(0);'), (0, ''), (0, '')),
    ('startup-leaf-counterexample', LEAF.replace('STARTUP', 'check(1);'), (134, 'CHILD'), (134, 'CHILD')),
)
for output in ('native', 'wasm-wasip1'):
    with tempfile.TemporaryDirectory(prefix='dev3-bool-root-') as directory:
        root = Path(directory)
        (root / 'src').mkdir()
        (root / 'wosy.toml').write_text(MANIFEST.format(output=output), encoding='utf-8')
        for name, source, main_flow, package in CASES:
            (root / 'src/main.w').write_text(source, encoding='utf-8')
            for scope, expected in (('--main-flow-only', main_flow), ('--declared-package', package)):
                for flags in ([], ['--all-errors']):
                    result = subprocess.run([CLI, 'check', scope, *flags], cwd=root, capture_output=True,
                                            text=True, timeout=15)
                    actual = (result.returncode, result.stderr)
                    print(name, output, scope, flags, expected, actual, flush=True)
                    assert actual == expected and not result.stdout, (name, output, scope, flags, expected, result)
                    assert {str(path.relative_to(root)) for path in root.rglob('*')} == {
                        'src', 'src/main.w', 'wosy.toml',
                    }
