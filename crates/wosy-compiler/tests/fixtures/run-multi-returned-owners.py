"""Execute the existing two-result allocation oracle on the native/WASI IR witnesses.

With WOSY_MULTI_RETURNED_OWNERS_IR_DIR set to a fresh directory, run the
three positive multiple_returned_owners_* ordinary_library tests. Then run
this script with that directory. Requires clang/wasm-ld 18 and wasmtime.
"""
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory


def main(ir_dir):
    control = Path(__file__).resolve().with_name("multi-returned-owners-control.c")
    for variant, expected in [("", 502), ("-discard", 500), ("-forward", 502)]:
        for route in ["standalone", "project"]:
            for target in ["native64", "wasm32"]:
                name = f"{target}-{route}{variant}"
                ir = ir_dir / f"{name}.ll"
                with TemporaryDirectory() as temp:
                    def invoke(*cmd, **options):
                        return subprocess.run(cmd, cwd=temp, check=True, **options)

                    oracle = Path(temp) / "oracle"
                    define = f"-DEXPECTED={expected}"
                    if target == "native64":
                        invoke("clang", "-ffunction-sections", "-Wl,--gc-sections", ir,
                               control, define, "-o", oracle)
                        invoke(oracle)
                    else:
                        opts = ["--target=wasm32-wasi", "-ffunction-sections", "-c"]
                        invoke("clang", *opts, ir, "-o", "witness.o")
                        invoke("clang", *opts, "-ffreestanding", "-DWASI", define,
                               control, "-o", "control.o")
                        invoke("wasm-ld", "--no-entry", "--gc-sections", "--export=check",
                               "witness.o", "control.o", "-o", oracle)
                        result = invoke("wasmtime", "run", "--invoke", "check", oracle,
                                        stdout=subprocess.PIPE, text=True)
                        if result.stdout.strip() != "0":
                            raise RuntimeError(f"{name}: allocator oracle returned {result.stdout!r}")
                    print(f"{name}: {expected}, both original bases released in order", flush=True)


if __name__ == "__main__":
    if len(sys.argv) != 2:
        raise SystemExit(f"usage: {Path(__file__).name} IR_DIRECTORY")
    main(Path(sys.argv[1]).resolve())
