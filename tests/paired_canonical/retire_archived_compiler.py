"""Retire only final intermediates of a disposable package archive.

The caller holds the shared build slot. The archive's three binaries have
already linked; no external or installed crate is a candidate for cleanup.
"""
import json
import os
from pathlib import Path
import sys


def retire(log, source, cargo_target, build_profile="debug"):
    if build_profile not in {"debug", "release"}:
        raise ValueError("unsupported Cargo output profile")
    charged = []
    expected = source / "crates/wosy-compiler/Cargo.toml"
    artifacts = [json.loads(line) for line in log.read_text().splitlines()]
    matches = [row for row in artifacts if row.get("reason") == "compiler-artifact"
               and Path(row["manifest_path"]) == expected
               and row["target"]["name"] == "wosy_compiler" and row["fresh"] is False]
    if len(matches) != 1:
        # An incomplete paired build may not have emitted a private archive
        # compiler at all. Never infer a filename from prior output.
        return []
    dependency_dir = cargo_target / build_profile / "deps"
    for filename in matches[0]["filenames"]:
        path = Path(filename)
        if (path.parent != dependency_dir or not path.name.startswith("libwosy_compiler-")
                or path.suffix not in {".rlib", ".rmeta"} or path.is_symlink() or not path.is_file()):
            continue
        # Check the archive's unique checkout path carried by Rust metadata.
        # The private archive must be exactly this Cargo phase's producer.
        proof = os.fsencode(source / "crates/wosy-compiler")
        with path.open("rb") as src:
            if path.stat().st_nlink != 1 or not carries_proof(src, proof):
                continue
        size = path.stat().st_size
        path.unlink()
        charged.append((str(path), size))
    return charged


def carries_proof(source, marker):
    previous = b""
    while block := source.read(1 << 20):
        if marker in previous + block:
            return True
        previous = block[-(len(marker) - 1):]
    return False


if __name__ == "__main__":
    if len(sys.argv) not in (4, 5):
        raise SystemExit("usage: retire_archived_compiler.py LOG SOURCE CARGO_TARGET [debug|release]")
    log, source, cargo_target = (Path(value).resolve(strict=True) for value in sys.argv[1:4])
    profile = sys.argv[4] if len(sys.argv) == 5 else "debug"
    for path, size in retire(log, source, cargo_target, profile):
        print(f"retired private archive intermediate: {path} ({size} bytes)", file=sys.stderr)
