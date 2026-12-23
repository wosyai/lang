#!/usr/bin/env python3
"""Verify ordinary Native backing cleanup, not allocator address reuse.

Requires clang/ELF linker on PATH and the Wosy CLI. Both variants use the
normal Native fixture builder. Only the observation link adds --wrap;
the partition and runtime are exactly the files emitted by Wosy.
"""
import hashlib
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

if len(sys.argv) != 4:
    raise SystemExit('usage: ownership-native-backing.py WOSY_CLI EXPECTED_CLI_SHA256 EXISTING_ARTIFACT_DIR')
cli = Path(sys.argv[1]).resolve(strict=True)
expected_cli_sha = sys.argv[2]
artifacts = Path(sys.argv[3]).resolve(strict=True)
repo = Path(__file__).resolve().parents[1]
observer = Path(__file__).with_name('ownership-native-backing-observer.c')
base = repo / 'tests/fixtures/build/generic_call_reservations'
source = (base / 'named-array-captured.w').read_bytes()

def replace_once(value, old, new):
    if value.count(old) != 1:
        raise ValueError(f'expected one occurrence of {old!r}')
    return value.replace(old, new, 1)

def digest(file):
    return hashlib.sha256(file.read_bytes()).hexdigest()

cli_id = digest(cli)
if cli_id != expected_cli_sha:
    raise ValueError(f'CLI SHA-256 mismatch: expected {expected_cli_sha}, got {cli_id}')

# Exact fixture bytes: never infer a callback or an exercise boundary from syntax.
a = replace_once(source, b'    $heap u8[2] result;\n', b'    $heap u8[32768] result;\n')
capture = b'            captured += 1;\n'
a = replace_once(a, capture, b'            if (address == null) { core.system_panic(); };\n' + capture)
start = b'observe(12, 0);\n'
a = replace_once(a, start, b'''unit() exercise = fn {
u8[] sentinel = relay(2);
sentinel[1] = 17;
sentinel[32767] = 91;
''' + start)
ending = b'if (released != 1535) { core.system_panic(); };\n%%end\n'
a = replace_once(a, ending, b'''if (released != 1535 || sentinel[1] != 17 || sentinel[32767] != 91) { core.system_panic(); };
};
exercise();
if (released != 153505) { core.system_panic(); };
%%end
''')
free = b'            unsafe { core.free(address, core.global_region()); }\n'
b = replace_once(a, free, b'')
out = Path(tempfile.mkdtemp(prefix='ownership-native-ab-', dir=artifacts))
print(out, flush=True)
with (out / 'receipt.log').open('w') as receipt:
    def record(s):
        print(s, file=receipt, flush=True)
        print(s, flush=True)
    record('checkout=' + subprocess.check_output(['git','-C',repo,'rev-parse','HEAD'], text=True).strip())
    record('expected_cli_sha256=' + expected_cli_sha)
    record('cli_sha256=' + cli_id + ' observer_sha256=' + digest(observer))
    common_runtime = None
    for tag, text, expect in [('A',a,'backings=3;free_order=1,2,0;live=000'),
                              ('B',b,'backings=3;free_order=;live=111')]:
        p = out / tag
        shutil.copytree(base / 'generic_call_reservations_native/project', p)
        (p / 'stdlib').symlink_to(repo / 'stdlib', target_is_directory=True)
        main = p / 'src/main.w'
        main.write_bytes(text)
        for verb in ['parse','build','run']:
            with (p / (verb+'.stdout')).open('wb') as so, (p / (verb+'.stderr')).open('wb') as se:
                subprocess.run([cli,verb,'app'],cwd=p,stdout=so,stderr=se,timeout=120,check=True)
            record(f'{tag} ordinary {verb} exit=0')
        ir = p / '.wosy/artifacts/app/dev/main'
        partition, runtime = ir / 'partition.ll', ir / 'runtime.ll'
        runtime_id = digest(runtime)
        if common_runtime is not None and common_runtime != runtime_id:
            raise ValueError('A/B do not have the same product runtime')
        common_runtime = runtime_id
        record(f'{tag} source_sha256={digest(main)} partition_sha256={digest(partition)} runtime_sha256={runtime_id}')
        binary = p / 'observed'
        subprocess.run(['clang',partition,runtime,observer,'-Wl,--wrap=__wosy_core_alloc',
                        '-Wl,--wrap=malloc','-Wl,--wrap=free','-o',binary],check=True,timeout=60)
        run = subprocess.run([binary],capture_output=True,text=True,timeout=60,check=True)
        if run.stderr.splitlines() != [expect]:
            raise ValueError(f'{tag} unexpected observation: {run.stderr!r}')
        record(f'{tag} observed exit=0 {expect}')
    if digest(cli) != cli_id:
        raise ValueError('CLI changed during the Native experiment')
    record('cli_sha256_after=' + cli_id)
