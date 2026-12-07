"""Compose a private installed-pipeline test from two pinned source revisions.

This stages source only. It never merges, installs or publishes anything.
Usage: compose-source.py RECIPE DEV3_GIT DEV6_GIT EMPTY_DESTINATION
"""
from pathlib import Path, PurePosixPath
import hashlib
import json
import os
import shutil
import subprocess
import sys
import tarfile
import tempfile


def sha(data):
    return hashlib.sha256(data).hexdigest()


def verified_relative(raw):
    name = PurePosixPath(raw)
    if name.is_absolute() or not name.parts or any(sub in (".", "..") for sub in name.parts) or str(name) != raw:
        raise ValueError(f"invalid staged relative path: {raw!r}")
    if name.parts[0] not in {".cargo", "crates", "stdlib", "Cargo.lock", "Cargo.toml"}:
        raise ValueError(f"not staged compiler source: {raw}")
    return name


def checkout_archive(source, revision, destination):
    if len(revision) != 40 or any(ch not in "0123456789abcdef" for ch in revision):
        raise ValueError(f"invalid revision: {revision}")
    verified = subprocess.check_output(["git", "-C", str(source), "rev-parse", "--verify",
                                        revision + "^{commit}"], text=True).strip()
    if revision != verified:
        raise ValueError(f"not the exact requested revision: {revision}")
    subprocess.run(["git", "-C", str(source), "archive", "-o", str(destination/"repo.tar"), revision], check=True)
    with tarfile.open(destination/"repo.tar") as archive:
        archive.extractall(destination/"tree", filter="data")
    return destination/"tree"


def compose(recipe, dev3, dev6, destination):
    plan = json.loads(recipe.read_text(encoding="utf-8"))
    if plan["version"] != 1:
        raise ValueError("unsupported source recipe")
    patch_path = recipe.with_suffix(".patch")
    if sha(patch_path.read_bytes()) != plan["patch_sha256"]:
        raise ValueError("source reconciliation patch differs")
    if not destination.is_dir() or any(destination.iterdir()):
        raise ValueError("destination must already exist and be empty")
    with tempfile.TemporaryDirectory(prefix="wosy-pinned-source-bases-") as work:
        work = Path(work)
        source = {}
        for label, repository in (("dev3", dev3), ("dev6", dev6)):
            entry = work / label
            entry.mkdir()
            source[label] = checkout_archive(repository, plan[label+"_commit"], entry)
        observed = {}
        for item in plan["files"]:
            relative = verified_relative(item["path"])
            if relative in observed:
                raise ValueError(f"duplicate staged path {relative}")
            if item["base"] != "new":
                base = source[item["base"]]/relative
                if not base.is_file() or base.is_symlink() or sha(base.read_bytes()) != item["base_sha256"]:
                    raise ValueError(f"wrong base content for {relative}")
                selected = destination/relative
                selected.parent.mkdir(parents=True, exist_ok=True)
                shutil.copyfile(base, selected)
            observed[relative] = item
        isolated = {**os.environ, "GIT_CEILING_DIRECTORIES": str(destination.parent)}
        subprocess.run(["git", "apply", "--whitespace=nowarn", "--check", patch_path],
                       cwd=destination, env=isolated, check=True)
        subprocess.run(["git", "apply", "--whitespace=nowarn", patch_path],
                       cwd=destination, env=isolated, check=True)
        produced = {PurePosixPath(str(path.relative_to(destination))) for path in destination.rglob("*") if path.is_file()}
        if produced != set(observed):
            raise ValueError("compiled source set differs from its recipe")
        for relative, item in observed.items():
            selected = destination/relative
            if selected.is_symlink() or sha(selected.read_bytes()) != item["sha256"]:
                raise ValueError(f"composed bytes differ for {relative}")


if __name__ == "__main__":
    if len(sys.argv)!=5:
        raise SystemExit(__doc__)
    compose(*(Path(arg).resolve() for arg in sys.argv[1:]))
