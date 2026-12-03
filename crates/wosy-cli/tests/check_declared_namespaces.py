"""Prove declared-only namespace resolution does not widen main flow."""
from pathlib import Path
import subprocess
import sys
import tempfile

from check_main_flow import MANIFEST


def main():
    binary = Path(sys.argv[1]).resolve(strict=True)
    manifest = MANIFEST.replace('name = "app"', 'name = "app"\nsource_root = "src"').replace(
        'root = "main.w"', 'root = "src/main.w"'
    )
    with tempfile.TemporaryDirectory() as temp:
        root = Path(temp)
        source = root / "src"
        source.mkdir()
        (source / "main.w").write_text("%%start\nu64 selected = 1;\n%%end\n")
        (source / "dormant.w").write_text('%%start\nchain=namespace app "middle.w";\n%%end\n')
        (source / "middle.w").write_text('%%start\nleaf=namespace app "leaf.w";\n%%end\n')
        leaf = source / "leaf.w"
        for layout in ("native", "wasm-wasip1"):
            (root / "wosy.toml").write_text(manifest.replace('output = "native"', f'output = "{layout}"'))
            for tail, err in (
                ("u64 value = 5;", b""),
                ('cycle=namespace app "dormant.w";', b"cycle"),
                ('missing=namespace app "absent.w";', b"absent.w"),
            ):
                leaf.write_text("%%start\n" + tail + "\n%%end\n")
                actual = subprocess.run([binary, "check", "--main-flow-only"],
                                        cwd=root, capture_output=True, timeout=15)
                assert (actual.returncode, actual.stdout, actual.stderr) == (0, b"", b""), actual
                declared = subprocess.run([binary, "check"], cwd=root, capture_output=True, timeout=15)
                if err:
                    assert declared.returncode != 0 and err in declared.stderr, declared
                else:
                    assert (declared.returncode, declared.stdout, declared.stderr) == (0, b"", b""), declared
            # An actual source-authored obligation in a declared-only
            # module must be checked, not merely parsed or dropped.
            leaf.write_text("%%start\nu64 value=5;\n%%end")
            (source / "dormant.w").write_text(
                '%%start\nchain=namespace app "middle.w";\n'
                'unit(i32) work=fn(n) {core.require(n==0, '
                '{.stdout="";.stderr="dormant requirement";.code=65;.files=[];});};\n%%end'
            )
            dormant = subprocess.run([binary, "check"], cwd=root, capture_output=True, timeout=15)
            assert (dormant.returncode, dormant.stdout, dormant.stderr) == (65, b"", b"dormant requirement"), dormant
            startup = subprocess.run([binary, "check", "--main-flow-only"],
                                     cwd=root, capture_output=True, timeout=15)
            assert (startup.returncode, startup.stdout, startup.stderr) == (0, b"", b""), startup
            (source / "dormant.w").write_text('%%start\nchain=namespace app "middle.w";\n%%end\n')

            (source / "boot.w").write_text("%%start\ni8 real_seed=3;\n%%end")
            for primary in (
                "%%start\ni8 selected=1;\n%%end",
                '%%start\nstartup=namespace app "boot.w";\ni8 selected=1;\n%%end',
            ):
                (source / "main.w").write_text(primary)
                for goal, code in (("out <= 127", 0), ("out != 7", 1)):
                    leaf.write_text(
                        "%%start\ni8(i8) identity=fn(value) { value };\n"
                        f"proof bounded for identity(entry) -> (out) ensures ({goal}) {{}}\n%%end"
                    )
                    for flags in ([], ["--all-errors"]):
                        named = subprocess.run([binary, "check", *flags], cwd=root,
                                               capture_output=True, timeout=15)
                        assert named.returncode == code and not named.stdout, named
                        if code:
                            assert b"src/leaf.w" in named.stderr and b"symbolic call can return 7" in named.stderr, named
                        else:
                            assert not named.stderr, named
                    actual = subprocess.run([binary, "check", "--main-flow-only"], cwd=root,
                                            capture_output=True, timeout=15)
                    assert (actual.returncode, actual.stdout, actual.stderr) == (0, b"", b""), actual

            (source / "main.w").write_text("%%start\nu64 selected=1;\n%%end")


if __name__ == "__main__":
    main()
