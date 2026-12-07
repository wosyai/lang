"""Require both installed halves to link the same source-local Cargo compiler libraries."""
import json
from pathlib import Path
import sys


def local_libraries(receipt, source):
    records = [json.loads(line) for line in receipt.read_text().splitlines()]
    result = {}
    for item in records:
        if item.get("reason") != "compiler-artifact" or not item["package_id"].startswith("path+"):
            continue
        target = item["target"]
        if "lib" not in target["kind"]:
            continue
        entry = Path(target["src_path"])
        if not entry.is_relative_to(source):
            raise ValueError(f"foreign library in candidate compilation: {entry}")
        if entry in result:
            raise ValueError(f"duplicate library receipt for {entry}")
        result[entry] = (tuple(item["filenames"]), item["profile"])
    return result


def verify(owner, cli, source):
    here = Path("crates/wosy-compiler/src/lib.rs")
    owner_libs = local_libraries(owner, source)
    cli_libs = local_libraries(cli, source)
    compiler = source / here
    if compiler not in owner_libs or compiler not in cli_libs:
        raise ValueError("missing canonical compiler artifact in one of the two Cargo receipts")
    for path, cli_output in cli_libs.items():
        if owner_libs.get(path) != cli_output:
            raise ValueError(f"installed halves did not share exact Cargo outputs for {path}")


if __name__ == "__main__":
    _, owner, cli, root = sys.argv
    verify(Path(owner), Path(cli), Path(root).resolve())
    print("Both installed images linked the same source-local compiler libraries and profile.")
