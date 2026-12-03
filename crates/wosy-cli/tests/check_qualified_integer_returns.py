"""Ordinary completed namespaces return the original typed integer result."""
from pathlib import Path
import subprocess
import sys
import tempfile

from check_main_flow import MANIFEST

PROVIDERS = (
    ("i32() calc=fn{5};", "", 5),
    ("i32(i32,i32) calc=fn(a,b){a+b};", "3,2", 5),
    ("i32(i32,i32) calc=fn(a,b){if(a>b){a}else{b}};", "2,7", 7),
    ("i32(i32,i32) calc=fn(a,b){if(a>b){a}else{b}};", "8,1", 8),
)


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
            (root / "wosy.toml").write_text(template.replace('output = "native"', f'output = "{layout}"'))
            for provider, arguments, value in PROVIDERS:
                (src / "library.w").write_text(f"%%start {provider} %%end")
                for expectation in (value, value + 1):
                    (src / "main.w").write_text(f"""%%start
lib=namespace app "library.w";
i32 actual=lib.calc({arguments});
core.require(actual=={expectation},{{.stdout="";.stderr="original imported return";.code=66;.files=[];}});
%%end""")
                    for scope in ((), ("--main-flow-only",)):
                        for budget in ((), ("--max-errors", "2"), ("--all-errors",)):
                            result = subprocess.run([binary, "check", *scope, *budget], cwd=root,
                                                    capture_output=True, timeout=15)
                            expected = ((0, b"", b"") if expectation == value else
                                        (66, b"", b"original imported return"))
                            assert (result.returncode, result.stdout, result.stderr) == expected, (
                                layout, provider, arguments, expectation, scope, budget, result)


if __name__ == "__main__":
    main()
