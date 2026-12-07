"""Expose actual evaluator callbacks only in the disposable observer build."""
import sys
from pathlib import Path

root = Path(sys.argv[1]).resolve()
if (root / ".git").exists():
    raise SystemExit("expected a disposable archive, not a Git checkout")
path = root / "crates/wosy-cli/src/installed_main_flow.rs"
source = path.read_text(encoding="utf-8")
if 'observe("restored", id, dependencies);' in source:
    raise SystemExit(0)
legacy_restore = "            self.expect_recorded(Request::Restore { query: Query::legacy(id, dependencies) });"
typed_restore = "            self.expect_recorded(Request::Restore { query: Query::new(id, dependencies) });"
evaluate = "        fn evaluated(&self, _id: [u8; 32], _dependencies: &[[u8; 32]]) {}"
assert source.count(legacy_restore) == source.count(typed_restore) == source.count(evaluate) == 1
source = source.replace(legacy_restore, legacy_restore + '\n            observe("restored", id, dependencies);')
source = source.replace(typed_restore, typed_restore + '\n            observe("restored", id, &dependencies.iter().map(|dep| dep.producer).collect::<Vec<_>>());')
source = source.replace(
    evaluate,
    '        fn evaluated(&self, id: [u8; 32], dependencies: &[[u8; 32]]) {\n'
    '            observe("evaluated", id, dependencies);\n'
    '        }',
)
line = "    let queries = Rc::new(Queries {"
assert source.count(line) == 1
observer = """
    fn observe(event: &str, id: [u8; 32], deps: &[[u8; 32]]) {
        if let Some(path) = std::env::var_os("WOSY_TEST_RECEIPT_PATH") {
            let mut trace = std::fs::OpenOptions::new().append(true).create(true).open(path)
                .expect("could not open Check query receipt trace");
            send(&mut trace, &(std::process::id(), event, id, deps))
                .expect("could not write Check query receipt trace");
        }
    }
"""
path.write_text(source.replace(line, observer + line), encoding="utf-8")
