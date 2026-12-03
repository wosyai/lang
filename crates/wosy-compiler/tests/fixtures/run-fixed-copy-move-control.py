"""Run with pinned .wosy-toolchain/activate.sh sourced:
python3 crates/wosy-compiler/tests/fixtures/run-fixed-copy-move-control.py /path/to/.wosy-toolchain
Requires the same offline Cargo registry, LLVM and build settings as compiler tests.
"""
import os
from pathlib import Path
import subprocess
import sys
import tempfile

fixture = Path(__file__).resolve().parent
repo = fixture.parents[3]
llvm = Path(sys.argv[1]).resolve(strict=True) / "llvm/usr"
clang = llvm / "bin/clang-18"
linker = llvm / "bin/wasm-ld-18"
harness = fixture / "fixed-copy-move-capacity-control.c"

with tempfile.TemporaryDirectory(prefix="wosy-fixed-copy-move-") as directory:
    tmp = Path(directory)
    env = dict(os.environ, WOSY_FIXED_OWNING_ARGUMENT_IR_DIR=str(tmp),
               LD_LIBRARY_PATH=str(llvm / "lib/x86_64-linux-gnu"))
    def run(*args):
        subprocess.run(args, cwd=repo, env=env, check=True)
    run("cargo", "test", "--offline", "-p", "wosy-compiler", "--lib",
        "fixed_copy_owning_argument_enters_sealed_runtime_formal_and_returns_one_owner")
    for route in ("standalone", "project"):
        exe = tmp / "control"
        run(clang, "-O0", harness, tmp / f"native64-{route}-control.ll", "-o", exe)
        run(exe)
        flags = ("--target=wasm32-unknown-wasi", "-O0", "-ffreestanding")
        run(clang, *flags, "-DWASI", "-c", harness, "-o", tmp / "harness.o")
        run(clang, *flags, "-c", tmp / f"wasm32-{route}-control.ll", "-o", tmp / "lesson.o")
        wasm = tmp / "control.wasm"
        run(linker, "--no-entry", "--export=check", tmp / "harness.o", tmp / "lesson.o", "-o", wasm)
        run("node", "--input-type=module", "-e",
            'import fs from "node:fs"; const {instance}=await WebAssembly.instantiate(fs.readFileSync(process.argv[1])); if(instance.exports.check()!==0) process.exit(1);', wasm)
        print(f"PASS Native64 and wasm32-WASI: {route}", flush=True)
