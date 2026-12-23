#!/usr/bin/env python3
"""Reproduce the isolated WASI owning-return backing allocator A/B control.

Run with the existing LLVM/Wasmtime toolchain on PATH and pass the Wosy CLI,
then an existing writable artifacts directory. The original fixture and the
product runtime are unchanged. This check covers this forwarding topology only.
"""
import difflib
import hashlib
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

if len(sys.argv) != 3:
    raise SystemExit('usage: ownership-backing-reuse.py WOSY_CLI ARTIFACT_DIR')
repo = Path(__file__).resolve().parent.parent
cli, artifacts = (Path(x).resolve(strict=True) for x in sys.argv[1:])
wrapper = Path(__file__).with_name('ownership-backing-reuse-start.ll')
fixtures = repo / 'tests/fixtures/build'
source = (fixtures / 'generic_call_reservations/named-array-captured.w').read_text()

def once(text, old, new):
    if text.count(old) != 1:
        raise ValueError(f'expected one source marker: {old!r}')
    return text.replace(old, new, 1)

def sha(data):
    return hashlib.sha256(data).hexdigest()

if sha(wrapper.read_bytes()) != '3b7db78a78b7567768464115fe62a892f3ec66fb4cf41dffa945bfc0a64e1e0f':
    raise RuntimeError('test-only allocator observer differs from AB3')
free = next(line for line in source.splitlines(keepends=True) if 'core.free(address, core.global_region());' in line)
a = once(source, '    $heap u8[2] result;', '    $heap u8[32768] result;')
a = once(a, '            captured += 1;\n', '            if (address == null) { core.system_panic(); };\n            captured += 1;\n')
old = 'observe(12, 0);\nif (released != 15) { core.system_panic(); };\nobserve(32, 15);\nif (released != 1535) { core.system_panic(); };\n'
start = 'u8[] sentinel = relay(2);\nsentinel[1] = 17;\nsentinel[32767] = 91;\n'
round_ = 'released = 0;\nobserve(12, 0);\nif (released != 15 || sentinel[1] != 17 || sentinel[32767] != 91) { core.system_panic(); };\n'
a = once(a, old, start + round_ * 32)
b = once(a, free, '')
for value, expected in [(a, '5920689e8e78c1ed7f8606ef5db801aae723ce11527f073c1f270d28e23f6472'), (b, '0d71c760fe9e7d50dc6460e609ac3a5787217f3caa826122bb4fd0d1bd44ede6')]:
    if sha(value.encode()) != expected:
        raise RuntimeError('derived source differs from AB3')
comparison = [x for x in difflib.ndiff(a.splitlines(keepends=True), b.splitlines(keepends=True)) if x[0] in '+-']
if comparison != ['- ' + free]:
    raise RuntimeError('not a one-line deletion')
out = Path(tempfile.mkdtemp(prefix='ownership-backing-ab3-', dir=artifacts)).resolve()
print(out, flush=True)
(out / 'source.diff').write_text(''.join(difflib.unified_diff(a.splitlines(keepends=True), b.splitlines(keepends=True), fromfile='A/src/main.w', tofile='B/src/main.w')))
with (out / 'receipt.log').open('w') as receipt:
    print('base=' + subprocess.check_output(['git','-C',str(repo),'rev-parse','HEAD'], text=True).strip(), file=receipt, flush=True)
    print('cli_sha256=' + sha(cli.read_bytes()), file=receipt, flush=True)
    print('wasi_initial_bytes=524288 wasi_max_bytes=524288 tracked_bytes=32768', file=receipt, flush=True)
    for variant, value, run_rc in [('A',a,0), ('B',b,45)]:
        project = out / variant
        shutil.copytree(fixtures / 'runtime_array_wasm/project', project)
        (project / 'stdlib').symlink_to(repo / 'stdlib', target_is_directory=True)
        (project / 'src/main.w').write_text(value)
        shutil.copyfile(wrapper, project / 'scripts/start.ll')
        builder = project / 'scripts/build-wasm'
        flags = '        "--no-entry",\n'
        export = '        "--export=_start",\n'
        text = once(builder.read_text(), flags, flags + '        "--initial-memory=524288",\n        "--max-memory=524288",\n')
        builder.write_text(once(text, export, export + '        "--wrap=__wosy_core_alloc",\n'))
        for verb, rc in [('parse',0), ('build',0), ('run',run_rc)]:
            with (project / (verb + '.stdout')).open('wb') as stdout, (project / (verb + '.stderr')).open('wb') as stderr:
                result = subprocess.run([str(cli), verb, 'app'], cwd=project, stdout=stdout, stderr=stderr, timeout=120)
            row = f'{variant} {verb} exit={result.returncode} expected={rc}'
            print(row, file=receipt, flush=True)
            print(row, flush=True)
            if result.returncode != rc:
                raise SystemExit(f'{variant} {verb}: evidence at {out}')
