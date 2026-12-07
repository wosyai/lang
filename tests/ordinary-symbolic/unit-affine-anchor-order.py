"""Carry affine Unit argument classes across reversed and derived anchors."""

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
programs = {
    "reversed-anchor": """%%start
i8(i8) transform = fn(n) {
    if (n >= 0) { if (n <= 4) { 4 - n } else { -9 } } else { -9 }
};
unit(i8,i8) prune = fn(mapped,n) {
    if (n >= 0) { if (n <= 4) {
        core.narrow(mapped == 1 || mapped == 3, { .stdout = ""; .stderr = "CUT"; .code = 43; .files = []; });
        core.require(n == 1 || n == 3, { .stdout = ""; .stderr = "CHILD"; .code = 44; .files = []; });
    }; };
};
unit(i8) unused = fn(input) {
    i8 value = transform(input);
    prune(value,input);
    if (input >= 0) { if (input <= 4) {
        core.require(value == 1 || value == 3, { .stdout = ""; .stderr = "PARENT"; .code = 42; .files = []; });
    }; };
};
prune(3,1);
%%end""",
    "derived-anchor": """%%start
i8(i8) transform = fn(n) {
    if (n >= 0) { if (n <= 4) { 4 - n } else { -9 } } else { -9 }
};
i8(i8) reflect = fn(n) {
    if (n >= 0) { if (n <= 4) { 0 - n } else { 9 } } else { 9 }
};
unit(i8,i8) prune = fn(image,n) {
    if (n >= 0) { if (n <= 4) {
        core.narrow(image == -1 || image == -3, { .stdout = ""; .stderr = "CUT"; .code = 43; .files = []; });
        core.require(n == 1 || n == 3, { .stdout = ""; .stderr = "CHILD"; .code = 44; .files = []; });
    }; };
};
unit(i8) unused = fn(input) {
    i8 value = transform(input);
    i8 mirrored = reflect(value);
    prune(mirrored,value);
    if (input >= 0) { if (input <= 4) {
        core.require(value == 1 || value == 3, { .stdout = ""; .stderr = "PARENT"; .code = 42; .files = []; });
    }; };
};
prune(-1,1);
%%end""",
}
for output in ('native','wasm-wasip1'):
    with tempfile.TemporaryDirectory(prefix='dev3-unary-affine-history-') as directory:
        root = Path(directory)
        (root/'src').mkdir()
        (root/'wosy.toml').write_text(manifest.format(output=output))
        for label, program in programs.items():
            for wrong in (False, True):
                for scope in ('--main-flow-only','--declared-package'):
                    for flags in ([],['--all-errors']):
                        (root/'src/main.w').write_text(program.replace('core.require(n == 1 || n == 3','core.require(n == 1') if wrong else program)
                        result=subprocess.run([cli,'check',scope,*flags],cwd=root,capture_output=True,text=True,timeout=15)
                        expected = (44, 'CHILD') if wrong and scope == '--declared-package' else (0, '')
                        assert (result.returncode, result.stderr) == expected and not result.stdout, (label, output, wrong, scope, flags, expected, result)
                        print("PASS", label, output, wrong, scope, flags, flush=True)
                        assert not (root / '.wosy/artifacts').exists(), 'Check must not build'
    
