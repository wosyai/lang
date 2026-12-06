"""Inject the test-only snapshot emitter into a pristine Git archive, never a worktree."""
from pathlib import Path
import sys
tree=Path(sys.argv[1]).resolve()
if any((p/'.git').exists() for p in [tree]):
    raise SystemExit('expected a disposable git archive, not a checkout')
src=tree/'crates/wosy-cli/src'
main=src/'main.rs'
sentinel='fn main() -> ExitCode {'
insert='''
    if std::env::args().nth(1).as_deref() == Some("dev6-test-snapshot") {
        let root=std::env::current_dir().unwrap();
        return match dev6_test_snapshot::emit(&root, &std::env::args().nth(2).unwrap(), &std::env::args().nth(3).unwrap()) {
            Ok(()) => ExitCode::SUCCESS, Err(e) => { eprintln!("{e}"); ExitCode::FAILURE }
        };
    }
'''
data=main.read_text()
assert data.count(sentinel)==1 and 'mod dev6_test_snapshot;' not in data
with (src/'dev6_test_snapshot.rs').open('x') as f:
    f.write(Path(__file__).with_name('dev3_snapshot.rs').read_text())
main.write_text(data.replace(sentinel,'mod dev6_test_snapshot;\n'+sentinel+insert))
