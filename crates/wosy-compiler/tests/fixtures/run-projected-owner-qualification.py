"""Run the benign projected-owner IR artifacts with the pinned Linux LLVM tools.

First create an output directory and set WOSY_PROJECTED_OWNER_QUALIFICATION_IR_DIR
to it while running the llvm::tests::projected_owner_ Rust checks. Then pass
that directory and the existing .wosy-toolchain directory to this script.
"""
import os
from pathlib import Path
import subprocess
import sys
import tempfile

ir_dir, toolchain = (Path(arg).resolve(strict=True) for arg in sys.argv[1:3])
fixtures = Path(__file__).resolve(strict=True).parent
llvm = toolchain / "llvm/usr"
clang = llvm / "bin/clang-18"
link = llvm / "bin/wasm-ld-18"
env = os.environ | {"LD_LIBRARY_PATH": str(llvm / "lib/x86_64-linux-gnu")}


def run(*args):
    subprocess.run(list(map(str, args)), check=True, env=env)


with tempfile.TemporaryDirectory(prefix="projected-owner-", dir=ir_dir) as tmp:
    work = Path(tmp)
    for row in ("direct", "moved", "ordinary", "composed", "recursive", "loan-only", "two-fields", "partial", "branch-partial", "indexed-partial", "lexical-retire", "ordinary-fallible", "projected-return", "projected-return-sibling", "cross-field", "direct-field", "cross-root", "projected-standard-fallible"):
        mode = "two-fields" if row in ("partial", "branch-partial", "indexed-partial", "lexical-retire") else row
        if row in ("direct-field", "cross-root"):
            mode = "cross-field"
        runtime = fixtures / ("ordinary-fallible-returned-array.c" if row in ("ordinary-fallible", "projected-standard-fallible")
                              else "projected-owner-qualification.c")
        flags = ("-D" + mode.upper().replace("-", "_"),) if mode not in ("direct", "moved", "ordinary-fallible", "projected-standard-fallible") else ()
        if row == "indexed-partial":
            flags += ("-DINDEXED_PARTIAL",)
        if row == "projected-return-sibling":
            flags += ("-DPROJECTED_RETURN",)
        native = work / "check-native"
        run(clang, "-O0", *flags, runtime, ir_dir / f"native64-{row}.ll", "-o", native)
        run(native)
        print(f"Native64 {row}: expected values, sizes, retirements and pool sentinels", flush=True)

        target = "--target=wasm32-unknown-wasi"
        authored, stub, wasm = work / "wosy.o", work / "trace.o", work / "check.wasm"
        run(clang, target, "-O0", "-c", ir_dir / f"wasm32-{row}.ll", "-o", authored)
        run(clang, target, "-O0", "-DWASI", "-ffreestanding", *flags, "-c", runtime, "-o", stub)
        run(link, "--no-entry", "--export=check", authored, stub, "-o", wasm)
        run("node", "--input-type=module", "-e", """
import fs from "node:fs";
const {instance:{exports:e}} = await WebAssembly.instantiate(fs.readFileSync(process.argv[1]));
if (e.check() !== 0) throw new Error("projected-owner qualification failed");
""", wasm)
        print(f"Wasm32 {row}: expected values, sizes, retirements and pool sentinels", flush=True)
