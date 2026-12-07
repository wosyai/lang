"""Replay exact startup branches and keep lexical snapshots across writes."""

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
unit(i8) run = fn(entry) {
    if (entry < 5) {
        i8 saved = entry;
        i8 flipped = 4 - entry;
        entry = 7;
        core.require(entry == 7, { .stdout = ""; .stderr = "WRITE"; .code = 61; .files = []; });
        core.require(saved == 3, { .stdout = ""; .stderr = "SAVED"; .code = 62; .files = []; });
        core.require(flipped == 1, { .stdout = ""; .stderr = "FLIPPED"; .code = 63; .files = []; });
    };
};
run(START);
%%end'''
COMPOUND = PROGRAM.replace(
    'core.require(saved == 3, { .stdout = ""; .stderr = "SAVED"; .code = 62; .files = []; });'
    '\n        core.require(flipped == 1, { .stdout = ""; .stderr = "FLIPPED"; .code = 63; .files = []; });',
    'core.require(saved == 3 && flipped == 1, { .stdout = ""; .stderr = "COMPOUND"; .code = 64; .files = []; });',
)
CASES = (
    ('compound-reached-pass', 3, COMPOUND, 0, ''),
    ('compound-fails-early', 2, COMPOUND, 64, 'COMPOUND'),
    ('compound-fails-late', 3, COMPOUND.replace('flipped == 1','flipped == 2'), 64, 'COMPOUND'),
    ('untaken-write', 5, PROGRAM, 0, ''),
    ('reached-write-and-earlier-values', 3, PROGRAM, 0, ''),
    ('bad-earlier-value-is-not-overwritten', 2, PROGRAM.replace('flipped == 1', 'flipped == 2'), 62, 'SAVED'),
    ('two-bad-earlier-values-retain-quota', 2, PROGRAM, 62, 'SAVED'),
    ('bad-derived-value-is-not-overwritten', 3, PROGRAM.replace('4 - entry', '5 - entry'), 63, 'FLIPPED'),
    ('reached-write-changes-the-formal', 3, PROGRAM.replace('entry = 7;', 'entry = 6;'), 61, 'WRITE'),
)

for output in ('native', 'wasm-wasip1'):
    with tempfile.TemporaryDirectory(prefix='wosy-startup-lexical-write-') as directory:
        root = Path(directory)
        (root / 'src').mkdir()
        (root / 'wosy.toml').write_text(MANIFEST.format(output=output), encoding='utf-8')
        for name, start, program, code, diagnostic in CASES:
            (root / 'src/main.w').write_text(program.replace('START', str(start)), encoding='utf-8')
            for flags in ([], ['--all-errors']):
                result = subprocess.run([CLI, 'check', '--main-flow-only', *flags], cwd=root,
                                        capture_output=True, text=True, timeout=15)
                expected = (code, 'SAVEDFLIPPED' if flags and name == 'two-bad-earlier-values-retain-quota' else diagnostic)
                assert (result.returncode, result.stderr) == expected and not result.stdout, (
                    output, name, flags, expected, result)
                assert not (root / '.wosy/artifacts').exists(), 'Check must not build'
                print('PASS', output, name, flags, flush=True)
