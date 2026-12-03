"""Check authentic startup and dormant proof witnesses in one catalog."""
from pathlib import Path
import subprocess
import sys
import tempfile

from check_main_flow import MANIFEST

MAIN = '''%%start
{namespace}
i8(i8) identity = fn(value) {{ value }};
proof exact for identity(entry) -> (out) where (entry == 3) ensures ({goal}) {{}}
i8 answer = identity(3);
%%end
'''
DORMANT = '''%%start
leaf = namespace app "leaf.w";
i8(i8) identity = fn(value) {{ value }};
proof exact for identity(entry) -> (out) ensures ({goal}) {{}}
%%end
'''


def main():
    binary = Path(sys.argv[1]).resolve(strict=True)
    manifest = MANIFEST.replace('name = "app"', 'name = "app"\nsource_root = "src"').replace(
        'root = "main.w"', 'root = "src/main.w"'
    )
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        src = root / "src"
        src.mkdir()
        for leaf in ("leaf", "boot"):
            (src / f"{leaf}.w").write_text("%%start\ni8 seed = 4;\n%%end\n")
        for layout in ("native", "wasm-wasip1"):
            (root / "wosy.toml").write_text(manifest.replace('output = "native"', f'output = "{layout}"'))
            for namespace in ("", 'boot = namespace app "boot.w";'):
                for reached, dormant, expected in (
                    ("out == 3", "out <= 127", ()),
                    ("out != 3", "out <= 127", (b"src/main.w", b"call returned 3")),
                    ("out == 3", "out != 7", (b"src/dormant.w", b"symbolic call can return 7")),
                    ("out != 3", "out != 7", (
                        b"src/main.w", b"call returned 3", b"src/dormant.w", b"symbolic call can return 7"
                    )),
                ):
                    (src / "main.w").write_text(MAIN.format(namespace=namespace, goal=reached))
                    (src / "dormant.w").write_text(DORMANT.format(goal=dormant))
                    actual = subprocess.run([binary, "check", "--main-flow-only"],
                                            cwd=root, capture_output=True, timeout=15)
                    has_reached_failure = reached == "out != 3"
                    assert actual.returncode == int(has_reached_failure), (layout, namespace, reached, actual)
                    assert (b"call returned 3" in actual.stderr) == has_reached_failure, actual
                    assert b"src/dormant.w" not in actual.stderr, actual
                    for flags in ((), ("--max-errors", "2"), ("--all-errors",)):
                        result = subprocess.run([binary, "check", *flags],
                                                cwd=root, capture_output=True, timeout=15)
                        expected_code = 1 if expected else 0
                        assert (result.returncode, result.stdout) == (expected_code, b""), (layout, namespace, flags, result)
                        assert bool(result.stderr) == bool(expected), result
                        visible = expected if flags or len(expected) != 4 else expected[:2]
                        assert all(piece in result.stderr for piece in visible), (layout, namespace, flags, visible, result)
                        if len(expected) == 4:
                            if flags:
                                assert result.stderr.index(expected[1]) < result.stderr.index(expected[3]), result
                            else:
                                assert expected[3] not in result.stderr, result


if __name__ == "__main__":
    main()
