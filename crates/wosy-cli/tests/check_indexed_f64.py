"""Exercise the public Check CLI with both target layouts and scopes.

Run with: python3 crates/wosy-cli/tests/check_indexed_f64.py target/debug/wosy
"""
from pathlib import Path
import subprocess
import sys
import tempfile

from check_main_flow import MANIFEST

PROGRAM = """%%start
f64[2][2] matrix = [[2.0, 3.125], [4.0, 5.0]];
f64(u64, u64, f64, f64) update = fn(row, col, first, last) {
    matrix[row][col] = first;
    matrix[row][col] = last;
    matrix[row][col]
};
f64 answer = update(1, 0, 1.5, 9.5);
f64 stored = matrix[1][0];
f64 neighbor = matrix[0][1];
f64[2][2] captured = matrix;
f64[2][2] preserved = captured;
f64(u64, u64, f64) change_copy = fn(row, col, value) {
    captured[row][col] = value;
    captured[row][col]
};
f64 next = update(1, 0, 2.5, 10.5);
f64 snapshot = captured[1][0];
f64 changed_copy = change_copy(1, 0, 12.5);
f64 current = matrix[1][0];
f64 preserved_value = preserved[1][0];
f64 copied_neighbor = captured[0][1];
core.require(answer == 9.5, { .stdout = ""; .stderr = "last write"; .code = 71; .files = []; });
core.require(neighbor == 3.125, { .stdout = ""; .stderr = "neighbor"; .code = 72; .files = []; });
core.require(stored == 9.5, { .stdout = ""; .stderr = "stored value"; .code = 73; .files = []; });
core.require(snapshot == 9.5, { .stdout = ""; .stderr = "snapshot"; .code = 74; .files = []; });
core.require(current == 10.5, { .stdout = ""; .stderr = "current value"; .code = 75; .files = []; });
core.require(changed_copy == 12.5, { .stdout = ""; .stderr = "changed copy"; .code = 76; .files = []; });
core.require(preserved_value == 9.5, { .stdout = ""; .stderr = "preserved copy"; .code = 77; .files = []; });
core.require(copied_neighbor == 3.125, { .stdout = ""; .stderr = "copied neighbor"; .code = 78; .files = []; });
%%end
"""


def main():
    binary = Path(sys.argv[1]).resolve(strict=True)
    manifest = MANIFEST.replace('name = "app"', 'name = "app"\nsource_root = "src"').replace(
        'root = "main.w"', 'root = "src/main.w"'
    )
    with tempfile.TemporaryDirectory() as folder:
        root = Path(folder)
        (root / "src").mkdir()
        for layout in ("native", "wasm-wasip1"):
            (root / "wosy.toml").write_text(manifest.replace('output = "native"', f'output = "{layout}"'))
            for program, code, message in (
                (PROGRAM, 0, b""),
                (PROGRAM.replace("answer == 9.5", "answer == 1.5"), 71, b"last write"),
                (PROGRAM.replace("neighbor == 3.125", "neighbor == 5.0"), 72, b"neighbor"),
                (PROGRAM.replace("stored == 9.5", "stored == 4.0"), 73, b"stored value"),
                (PROGRAM.replace("snapshot == 9.5", "snapshot == 10.5"), 74, b"snapshot"),
                (PROGRAM.replace("current == 10.5", "current == 12.5"), 75, b"current value"),
                (PROGRAM.replace("changed_copy == 12.5", "changed_copy == 9.5"), 76, b"changed copy"),
                (PROGRAM.replace("preserved_value == 9.5", "preserved_value == 12.5"), 77, b"preserved copy"),
                (PROGRAM.replace("copied_neighbor == 3.125", "copied_neighbor == 4.0"), 78, b"copied neighbor"),
            ):
                (root / "src/main.w").write_text(program)
                for flags in ((), ("--main-flow-only",)):
                    result = subprocess.run([binary, "check", *flags], cwd=root, capture_output=True, timeout=15)
                    assert (result.returncode, result.stdout, result.stderr) == (code, b"", message), (
                        layout, flags, code, result
                    )


if __name__ == "__main__":
    main()
