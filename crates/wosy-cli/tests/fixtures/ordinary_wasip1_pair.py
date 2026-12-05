"""Fixture for the ordinary selected tool ABI, not the private known-image gate."""
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

def evaluator_import_shape(module):
    """Audit guest imports only; this does not qualify the host tools."""
    image = module.read_bytes()
    if image[:8] != b"\0asm\x01\0\0\0":
        raise ValueError("expected core Wasm v1")
    data = memoryview(image)

    def number(section, offset):
        result = 0
        for shift in range(0, 35, 7):
            if offset >= len(section):
                raise ValueError("truncated Wasm integer")
            byte = section[offset]
            offset += 1
            if shift == 28 and byte > 15:
                raise ValueError("Wasm integer beyond u32")
            result |= (byte & 127) << shift
            if byte < 128:
                return result, offset
        raise ValueError("invalid Wasm integer")

    def name(section, offset):
        size, offset = number(section, offset)
        end = offset + size
        if end > len(section):
            raise ValueError("truncated Wasm name")
        return bytes(section[offset:end]).decode("utf-8"), end

    allowed = {"fd_write", "proc_exit"}
    seen = set()
    audited_imports = False
    offset = 8
    while offset < len(data):
        section_id = data[offset]
        size, offset = number(data, offset + 1)
        end = offset + size
        if end > len(data):
            raise ValueError("truncated Wasm section")
        if section_id == 2:
            if audited_imports:
                raise ValueError("duplicate Wasm import section")
            audited_imports = True
            imports = data[offset:end]
            count, index = number(imports, 0)
            for _ in range(count):
                namespace, index = name(imports, index)
                field, index = name(imports, index)
                if (index >= len(imports) or imports[index] != 0
                        or namespace != "wasi_snapshot_preview1"
                        or field not in allowed or field in seen):
                    raise ValueError(f"unexpected evaluator import {namespace}.{field}")
                _, index = number(imports, index + 1)  # function type index
                seen.add(field)
            if index != len(imports):
                raise ValueError("trailing bytes in Wasm imports")
        offset = end
    if seen != allowed:
        raise ValueError("fixture did not link both evaluator ABI functions")
    return {"module_sha256": hashlib.sha256(image).hexdigest(), "imports": sorted(seen)}


def sample_evaluator_scratch(module):
    if not Path("audit-evaluator-footprint").exists():
        return
    active = list(module.parent.parent.glob("wosy-evaluator-*"))
    count = sum(
        file.stat().st_size
        for stage in active
        for file in (stage / "evaluator.ll", stage / "comptime-manifest", stage / "evaluator.module")
        if file.is_file()
    )
    with Path("evaluator-footprint").open("a") as log:
        print(len(active), count, file=log)


def require_no_forensic_spool():
    if not Path("assert-no-forensic-staging").exists():
        return
    cwd = Path.cwd()
    for fd in Path(f"/proc/{os.getppid()}/fd").iterdir():
        try:
            target = fd.readlink()
        except FileNotFoundError:
            continue
        if target.parent == cwd and target.name.startswith("#") and target.name.endswith(" (deleted)"):
            raise RuntimeError("ordinary builder depends on anonymous optional evaluator storage")


operation, *args = sys.argv[1:]
if operation == "build":
    require_no_forensic_spool()
    if Path("audit-compiler-reuse").exists():
        with Path("evaluator-builds").open("ab") as log:
            log.write(b"build\n")
    ir, output, manifest = map(Path, args)
    module = Path(json.loads(manifest.read_text())["executable"])
    assert module.parent == output
    with tempfile.TemporaryDirectory(dir=output) as temp:
        directory = Path(temp)
        start = directory / "start.ll"
        start.write_text('''target triple = "wasm32-wasi"
declare i32 @main()
declare void @proc_exit(i32) #0
define void @_start() {
entry:
    %status = call i32 @main()
    call void @proc_exit(i32 %status)
    unreachable
}
attributes #0 = { noreturn "wasm-import-module"="wasi_snapshot_preview1" "wasm-import-name"="proc_exit" }
''')
        allowed = directory / "allowed.txt"
        allowed.write_text("fd_write\nproc_exit\n")
        for source, name in ((ir, "evaluator.o"), (start, "start.o")):
            subprocess.run(["clang", "--target=wasm32-wasi", "-O2", "-c", "-x", "ir",
                            source, "-o", directory / name], check=True)
        subprocess.run(["wasm-ld", "--no-entry", "--export=_start", "--export-memory",
                        f"--allow-undefined-file={allowed}", directory / "evaluator.o",
                        directory / "start.o", "-o", module], check=True)
    sample_evaluator_scratch(module)
    if Path("audit-evaluator-footprint").exists():
        with Path("evaluator-imports").open("a") as log:
            print(json.dumps(evaluator_import_shape(module)), file=log)

elif operation in ("artifact-check", "artifact-build", "artifact-build-min", "artifact-build-ordered",
                   "artifact-build-ordered-project", "artifact-build-exported", "artifact-build-footprint"):
    require_no_forensic_spool()
    if operation == "artifact-check":
        ir, runtime, output = map(Path, args[:3])
        expected = int(args[3])
    else:
        ir, directory, manifest, runtime = map(Path, args)
        metadata = json.loads(manifest.read_text())
        output = Path(metadata["executable"])
        assert output.parent == directory
        expected = -2147483648 if operation == "artifact-build-min" else 10
        if Path("refuse-final-builder").is_file():
            sys.exit(72)
    if operation == "artifact-build-ordered-project":
        expectation = Path("expected-project-capture")
        captured = int(expectation.read_text()) if expectation.exists() else 14
        checks = [("first", captured), ("second", captured ^ 4), ("tied", 4)]
    elif operation == "artifact-build-ordered":
        checks = [("first", 14), ("second", 10), ("tied", 4)]
    elif operation == "artifact-build-exported":
        if Path("audit-compiler-reuse").exists():
            with Path("final-builds").open("ab") as log:
                log.write(b"build\n")
        import tomllib
        target, profile, _ = metadata["identity"]["artifact_identity"].split(":")
        authored = tomllib.loads(Path("wosy.toml").read_text())["targets"][target]
        artifact_name = authored["profiles"][profile]["main_artifact"]
        roster = authored["artifacts"][artifact_name]["profiles"][profile]["exports"]
        expectation = Path("expected-north")
        north = int(expectation.read_text()) if expectation.exists() else 10
        returns = {"first": 34, "again": 34, "other": north}
        checks = [(label, returns[declaration]) for label, declaration in roster.items()]
    elif operation == "artifact-build-footprint":
        checks = list(json.loads(Path("expected-exports.json").read_text()).items())
        with Path("footprint-final-builds").open("ab") as log:
            log.write(b"build\n")
    else:
        checks = [("bypass", 37), ("first", 34), ("repeated", 34), ("different", expected)]
    export_check = operation in ("artifact-build-exported", "artifact-build-footprint")
    checker = []
    previous = "true"
    for index, (binding, value) in enumerate(checks):
        if operation == "artifact-build-ordered-project":
            # Observe the actual entry-module globals, not another same-named slot.
            binding = "wosy_global__" + "__".join(
                part.encode().hex() for part in ("app", "main.w", binding)
            )
        read = f"call i32 @{binding}()" if export_check else f"load i32, ptr @{binding}"
        checker.append(f"  %v{index} = {read}")
        checker.append(f"  %q{index} = icmp eq i32 %v{index}, {value}")
        checker.append(f"  %all{index} = and i1 {previous}, %q{index}")
        previous = f"%all{index}"
    with tempfile.TemporaryDirectory(dir=output.parent) as temp:
        directory = Path(temp)
        observed = directory / "observed.ll"
        observed.write_text(ir.read_text() + f"""
; Test-only observer in the same module as the ordinary private globals.
define i32 @wosy_test_startup_values() {{
entry:
{chr(10).join(checker)}
    %status = select i1 {previous}, i32 0, i32 73
    ret i32 %status
}}
""")
        start = directory / "artifact-start.ll"
        start.write_text('''target triple = "wasm32-wasi"
declare i32 @__original_main()
declare i32 @wosy_test_startup_values()
declare void @proc_exit(i32) #0
define void @_start() {
entry:
    %main = call i32 @__original_main()
    %checked = call i32 @wosy_test_startup_values()
    %status = or i32 %main, %checked
    call void @proc_exit(i32 %status)
    unreachable
}
attributes #0 = { noreturn "wasm-import-module"="wasi_snapshot_preview1" "wasm-import-name"="proc_exit" }
''')
        allowed = directory / "allowed.txt"
        allowed.write_text("fd_write\nproc_exit\n")
        objects = []
        for source, name in ((observed, "artifact.o"), (start, "artifact-start.o"), (runtime, "runtime.o")):
            object_file = directory / name
            subprocess.run(["clang", "--target=wasm32-wasi", "-c", "-x", "ir",
                            source, "-o", object_file], check=True)
            objects.append(object_file)
        exports = [f"--export={name}" for name, _ in checks] if export_check else []
        subprocess.run(["wasm-ld", "--no-entry", "--export=_start", "--export-memory", *exports,
                        f"--allow-undefined-file={allowed}", *objects, "-o", output], check=True)
    if operation == "artifact-build-exported" and Path("edit-after-final-link").is_file():
        entry = Path("main.w")
        entry.write_text(entry.read_text().replace("%%end", "# WHY: edit after linked output\n%%end"))
    if operation == "artifact-check":
        sys.exit(subprocess.run(["wasmtime", "run", "-C", "cache=n", output]).returncode)
elif operation == "artifact-run":
    manifest, separator = args
    assert separator == "--"
    module = json.loads(Path(manifest).read_text())["executable"]
    sys.exit(subprocess.run(["wasmtime", "run", "-C", "cache=n", module]).returncode)
elif operation == "ordered-run":
    manifest, = map(Path, args)
    module = json.loads(manifest.read_text())["executable"]
    inventory_requested = Path("audit-evaluator-footprint").exists()
    opened = evaluator_import_shape(Path(module)) if inventory_requested else None
    completed = subprocess.run(["wasmtime", "run", "-C", "cache=n", module], capture_output=True)
    sys.stderr.buffer.write(completed.stderr)
    result = completed.stdout
    if not completed.returncode:
        if result == b"10\n" and os.environ.get("WOSY_FIXTURE_ALTERNATE_EVALUATOR") == "1":
            result = b"12\n"
        if result == b"10\n" and Path("different-result").exists():
            # Simulate a configured host runner changing its delivered
            # value without a source, configuration, or watch change.
            result = b"11\n"
        with Path("evaluator-order").open("ab") as log:
            log.write(result)
        if opened is not None:
            with Path("evaluator-run-imports").open("a") as log:
                print(json.dumps({**opened, "terminal": result.decode("ascii")}), file=log)
        if result == b"10\n" and Path("refuse-second-evaluator").exists():
            sys.exit(74)
        watch_edit = Path("edit-watch-at-evaluator-output")
        if watch_edit.is_file() and result == watch_edit.read_bytes():
            Path("interlock.txt").write_text("edited by evaluator fixture\n")
        refused = Path("refuse-evaluator-output")
        if refused.is_file() and result == refused.read_bytes():
            sys.exit(74)
    sys.stdout.buffer.write(result)
    sys.exit(completed.returncode)
elif operation == "run":
    manifest, = map(Path, args)
    module = json.loads(manifest.read_text())["executable"]
    alternate = Path("ordinary-typed-test-world-result")
    if alternate.is_file():
        completed = subprocess.run(["wasmtime", "run", "-C", "cache=n", module], capture_output=True)
        sys.stderr.buffer.write(completed.stderr)
        if completed.returncode != 0:
            sys.exit(completed.returncode)
        result = json.loads(completed.stdout)
        leaf = result
        while isinstance(leaf[0], list):
            leaf = leaf[0]
        leaf[0] = int(alternate.read_text())
        print(json.dumps(result, separators=(",", ":")))
        sys.exit(0)
    sys.exit(subprocess.run(["wasmtime", "run", "-C", "cache=n", module]).returncode)
else:
    raise ValueError(operation)
