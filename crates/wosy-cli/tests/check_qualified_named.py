"""Test same-package qualified proof diagnostics on the real Check CLI."""
from pathlib import Path
import subprocess
import sys
import tempfile

from check_main_flow import MANIFEST

PROGRAM = """%%start
i8(i8) echo = fn(value) {{ value }};
proof {name} for echo(entry) -> (out) ensures ({goal}) {{}}
%%end
"""


def main():
    binary = Path(sys.argv[1]).resolve(strict=True)
    template = MANIFEST.replace('name = "app"', 'name = "app"\nsource_root = "src"').replace(
        'root = "main.w"', 'root = "src/main.w"'
    )
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        src = root / "src"
        src.mkdir()
        (src / "boot.w").write_text('%%start leaf=namespace app "leaf.w"; %%end')
        for layout in ("native", "wasm-wasip1"):
            (root / "wosy.toml").write_text(template.replace('output = "native"', f'output = "{layout}"'))
            for imported in ("", 'boot=namespace app "boot.w";'):
                (src / "main.w").write_text(
                    f'%%start {imported} lib=namespace app "leaf.w"; i8 actual=lib.echo(3); %%end')
                for active, dormant in ((True, True), (False, True), (True, False), (False, False)):
                    (src / "leaf.w").write_text(PROGRAM.format(
                        name="reached", goal="out == 3" if active else "out != 3"))
                    (src / "dormant.w").write_text(PROGRAM.format(
                        name="untouched", goal="out <= 127" if dormant else "out != 7"))
                    for scope in ((), ("--main-flow-only",)):
                        for budget in ((), ("--max-errors", "2"), ("--all-errors",)):
                            result = subprocess.run([binary, "check", *scope, *budget],
                                                    cwd=root, capture_output=True, timeout=15)
                            expect_dormant = not scope and not dormant
                            shown_dormant = expect_dormant and (bool(budget) or active)
                            assert (result.returncode, result.stdout) == (int(not active or expect_dormant), b""), result
                            assert (b"call returned 3" in result.stderr) == (not active), result
                            assert (b"symbolic call can return 7" in result.stderr) == shown_dormant, result
                            if not active:
                                assert b"src/main.w" in result.stderr and b"src/leaf.w" in result.stderr, result
                            if shown_dormant:
                                assert b"src/dormant.w" in result.stderr, result
                            if scope:
                                assert b"src/dormant.w" not in result.stderr, result


if __name__ == "__main__":
    main()
