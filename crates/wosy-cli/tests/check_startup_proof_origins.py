"""The real initializer origin is part of a named Check call-site identity."""
from pathlib import Path
import subprocess
import sys
import tempfile

from check_main_flow import MANIFEST
from check_qualified_named import PROGRAM


def main():
    binary = Path(sys.argv[1]).resolve(strict=True)
    template = MANIFEST.replace('name = "app"', 'name = "app"\nsource_root = "src"').replace(
        'root = "main.w"', 'root = "src/main.w"'
    )
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        src = root / "src"
        src.mkdir()
        for layout in ("native", "wasm-wasip1"):
            (src / "parallel.w").unlink(missing_ok=True)
            (root / "wosy.toml").write_text(template.replace('output = "native"', f'output = "{layout}"'))
            for direct in ("", 'lib=namespace app "leaf.w"; i8 root_result=lib.echo(5);'):
                (src / "main.w").write_text(f'%%start middle=namespace app "middle.w"; {direct} %%end')
                (src / "middle.w").write_text('%%start lib=namespace app "leaf.w"; i8 mid_result=lib.echo(3); %%end')
                for goal, actual_failure in (("out >= 3", False), ("out < 3", True)):
                    (src / "leaf.w").write_text(PROGRAM.format(name="reached", goal=goal))
                    for dormant_failure in (False, True):
                        (src / "dormant.w").write_text(PROGRAM.format(
                            name="detached", goal="out != 7" if dormant_failure else "out <= 127"))
                        for scope in ((), ("--main-flow-only",)):
                            for budget, limit in (((), 1), (("--max-errors", "2"), 2), (("--all-errors",), 3)):
                                result = subprocess.run([binary, "check", *scope, *budget], cwd=root,
                                                        capture_output=True, timeout=15)
                                witnesses = []
                                if actual_failure:
                                    witnesses.append((b"src/middle.w", b"call returned 3"))
                                    if direct:
                                        witnesses.append((b"src/main.w", b"call returned 5"))
                                if dormant_failure and not scope:
                                    witnesses.append((b"src/dormant.w", b"symbolic call can return 7"))
                                assert (result.returncode, result.stdout) == (int(bool(witnesses)), b""), (
                                    layout, direct, goal, dormant_failure, scope, budget, result)
                                last = -1
                                for index, (source, result_value) in enumerate(witnesses):
                                    if index >= limit:
                                        assert result_value not in result.stderr, result
                                    else:
                                        assert source in result.stderr and result_value in result.stderr, result
                                        current = result.stderr.index(result_value)
                                        assert current > last, result
                                        last = current
                                if scope:
                                    assert b"src/dormant.w" not in result.stderr, result

            # Structurally identical initializer sources intentionally use
            # the same local ordinal and different values. Both must appear.
            (src / "main.w").write_text(
                '%%start first=namespace app "middle.w"; second=namespace app "parallel.w"; %%end')
            (src / "parallel.w").write_text(
                (src / "middle.w").read_text().replace("echo(3)", "echo(5)"))
            (src / "leaf.w").write_text(PROGRAM.format(name="reached", goal="out < 3"))
            (src / "dormant.w").write_text(PROGRAM.format(name="detached", goal="out != 7"))
            for scope in ((), ("--main-flow-only",)):
                for budget in (("--max-errors", "2"), ("--all-errors",)):
                    result = subprocess.run([binary, "check", *scope, *budget], cwd=root,
                                            capture_output=True, timeout=15)
                    assert (result.returncode, result.stdout) == (1, b""), result
                    assert b"src/middle.w" in result.stderr and b"src/parallel.w" in result.stderr, result
                    assert result.stderr.index(b"call returned 3") < result.stderr.index(b"call returned 5"), result
                    assert (b"symbolic call can return 7" in result.stderr) == (not scope and budget == ("--all-errors",)), result


if __name__ == "__main__":
    main()
