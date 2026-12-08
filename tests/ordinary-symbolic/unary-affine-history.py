"""Retain exact unary affine return witnesses in bounded Check."""

from pathlib import Path
import sys, tempfile, subprocess
cli=Path(sys.argv[1]).resolve()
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
program="""%%start
i8(i8) transform = fn(n) {
    if (n >= 0) { if (n <= 4) { 4 - n } else { -9 } } else { -9 }
};
unit(i8) use = fn(input) {
    i8 value = transform(input);
    if (input == 1) {
        core.require(value == 3, { .stdout = ""; .stderr = "AFFINE"; .code = 41; .files = []; });
    };
};
%%end"""
for output in ('native','wasm-wasip1'):
    with tempfile.TemporaryDirectory(prefix='dev3-unary-affine-history-') as directory:
        root = Path(directory)
        (root/'src').mkdir()
        (root/'wosy.toml').write_text(manifest.format(output=output))
        for wrong in (False, True):
            for scope in ('--main-flow-only','--declared-package'):
                for flags in ([],['--all-errors']):
                    (root/'src/main.w').write_text(program.replace('value == 3','value == 4') if wrong else program)
                    result=subprocess.run([cli,'check',scope,*flags],cwd=root,capture_output=True,text=True,timeout=15)
                    expected = (41, 'AFFINE') if wrong and scope == '--declared-package' else (0, '')
                    assert (result.returncode, result.stderr) == expected and not result.stdout, result
                    assert not (root / '.wosy/artifacts').exists(), 'Check must not build'
                    print('PASS', output, wrong, scope, flags, flush=True)
