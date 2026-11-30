"""Private local test fixture for a real ordinary WASI artifact."""
import json
from pathlib import Path
import re
import subprocess
import sys

action, *args = sys.argv[1:]
if action == "build":
    if Path("audit-compiler-reuse").exists():
        with Path("final-builds").open("ab") as log:
            log.write(b"build\n")
    partition, output, pending, _runtime = map(Path, args)
    record = json.loads(pending.read_text())
    assert record["comptime"]["site"] in {"solve", "first"}
    assert len(record["comptime"]["observed_evaluators"]) in {1, 2}
    assert any(record["comptime"]["observed_evaluators"][0]["terminal"])
    probe, = re.findall(r"^declare i32 @(wosy_extern__\w+)\(i32\)", partition.read_text(), re.M)
    entry = output / "observer.ll"
    entry.write_text(f"""target triple = "wasm32-wasi"
@observed = internal global i32 0
declare i32 @main()
define i32 @{probe}(i32 %value) {{
 %prior = load i32, ptr @observed
 %shifted = mul i32 %prior, 100
 %encoded = add i32 %shifted, %value
 store i32 %encoded, ptr @observed
 ret i32 %value
}}
define i32 @observe_fixture() {{
 %status = call i32 @main()
 %actual = load i32, ptr @observed
 ret i32 %actual
}}
""")
    obj = output / "ordinary.o"
    ob = output / "observer.o"
    subprocess.run(["clang", "--target=wasm32-wasi", "-c", partition, "-o", obj], check=True)
    subprocess.run(["clang", "--target=wasm32-wasi", "-c", entry, "-o", ob], check=True)
    subprocess.run(["wasm-ld", "--no-entry", "--export=observe_fixture", obj, ob, "-o", record["executable"]], check=True)
else:
    manifest, separator = args
    assert action == "run" and separator == "--"
    record = json.loads(Path(manifest).read_text())
    subprocess.run(["wasmtime", "run", "-C", "cache=n", "--invoke", "observe_fixture", record["executable"]], check=True)
