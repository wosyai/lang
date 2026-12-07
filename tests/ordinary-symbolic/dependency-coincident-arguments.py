"""Verify that ordinary Check uses joint imported call arguments, not independent marginals."""

import pathlib
import subprocess
import sys
import tempfile

binary = pathlib.Path(sys.argv[1]).resolve(strict=True)

def package(path, project, layout, deps=''):
    (path / 'src').mkdir(parents=True)
    (path / 'wosy.toml').write_text(f'''
[package]
name = "{project}"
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
output = "{layout}"
builder = "never"
run_runner = "never"
[targets.app.profiles.dev]
main_artifact = "main"
{deps}
''', encoding='utf-8')

for layout in ('native', 'wasm-wasip1'):
    with tempfile.TemporaryDirectory(prefix='dev3-repeated-exact-') as base:
        root = pathlib.Path(base)
        dep = root / 'dep'
        package(root, 'app', layout, '[dependencies.dep]\npath="dep"')
        package(dep, 'dep', layout)
        app, lib = root / 'src/main.w', dep / 'src/main.w'
        for label, inputs, actuals, names, condition, output in (
            ('pair', ['entry'], ['entry', 'entry'], ['a', 'b'], 'a == b', 'b'),
            ('triple', ['entry'], ['entry', 'entry', 'entry'], ['a', 'b', 'c'], 'a == b && b == c', 'c'),
            ('nonadjacent', ['entry', 'other'], ['entry', 'other', 'entry'], ['a', 'b', 'c'], 'a == c && b >= -32768', 'c'),
        ):
            caller_ty = ','.join('i16' for _ in inputs)
            caller_parameters = ','.join(inputs)
            arguments = ','.join(actuals)
            ty = ','.join('i16' for _ in names)
            params = ','.join(names)
            guards = ' && '.join(['a <= 4', *(f'{p} >= 0' for p in names[1:])])
            caller = f'''%%start
depmod = namespace dep "main.w";
i16({caller_ty}) wrap = fn({caller_parameters}) {{ i16 result = depmod.choose({arguments}); result }};
proof consumer_claim for wrap({caller_parameters}) -> (out)
    where (entry >= 0 && entry <= 4) ensures (out == core.old(entry)) {{}}
%%end'''
            provider = f'''%%start
i16({ty}) choose = fn({params}) {{ if ({condition}) {{ {output} }} else {{ 7 }} }};
proof exact for choose({params}) -> (out)
    where ({guards}) ensures (out == core.old({output})) {{}}
%%end'''
            for flags in [[], ['--all-errors']]:
                for verdict, src, dep_src, wanted, present, absent in [
                    ('coincident',caller,provider,0,'','proof obligation failed'),
                    ('wrong caller',caller.replace('out == core.old(entry)','out != core.old(entry)'),provider,1,'consumer_claim','proof exact'),
                    ('wrong provider',caller,provider.replace(f'out == core.old({output})',f'out == core.old({output}) + 1'),1,'proof exact','consumer_claim'),
                ]:
                    app.write_text(src, encoding='utf-8')
                    lib.write_text(dep_src, encoding='utf-8')
                    result = subprocess.run([str(binary), 'check', '--declared-package', *flags], cwd=root,
                                            capture_output=True, text=True, timeout=15)
                    assert not (root / '.wosy/artifacts').exists(), 'Check must not build'
                    assert not (dep / '.wosy/artifacts').exists(), 'Check must not build the provider'
                    assert result.returncode == wanted and present in result.stderr and absent not in result.stderr, (
                        layout, label, verdict, flags, result.returncode, result.stdout, result.stderr)
                    print('PASS', layout, label, verdict, flags, flush=True)

        # The same source boundary inside a single package must retain both
        # independent inputs as well; package equality isn't source equality.
        app.write_text('''%%start
p = namespace app "minimum.w";
u128(u128,u128) wrap = fn(left, right) {
    u128 selected = p.minimum(left, right); selected
};
proof lower_left for wrap(left, right) -> (out) ensures (out <= core.old(left)) {}
proof lower_right for wrap(left, right) -> (out) ensures (out <= core.old(right)) {}
proof disjoint_range for wrap(left, right) -> (out)
    where (left >= 128 && right == 127) ensures (out == core.old(right)) {}
%%end''', encoding='utf-8')
        selection = root / 'src/minimum.w'
        selection.write_text('''%%start
u128(u128,u128) minimum = fn(left, right) {
    if (left < right) { left } else { right }
};
%%end''', encoding='utf-8')
        original = app.read_text(encoding='utf-8')
        for scope in ('--declared-package', '--main-flow-only'):
            for flags in [[], ['--all-errors']]:
                for wrong in (False, True):
                    app.write_text(
                        original.replace('out == core.old(right)', 'out == core.old(left)') if wrong else original,
                        encoding='utf-8',
                    )
                    result = subprocess.run([str(binary), 'check', scope, *flags], cwd=root,
                                            capture_output=True, text=True, timeout=15)
                    assert not (root / '.wosy/artifacts').exists(), 'Check must not build'
                    # The function is uncalled in startup; MainFlow does not
                    # select this package-only obligation, even if false.
                    rejected = wrong and scope == '--declared-package'
                    assert result.returncode == int(rejected), (layout, scope, wrong, flags, result.stdout, result.stderr)
                    assert ('disjoint_range' in result.stderr) == rejected, result
                    print('PASS', layout, 'independent axes', 'wrong' if wrong else 'correct', scope, flags, flush=True)
