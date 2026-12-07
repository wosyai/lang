"""Select only the produced binary of the exact package named by the stage."""
import json
from pathlib import Path
import sys


def verified_image(log, source, target, require_compiler):
    records = [json.loads(line) for line in log.read_text().splitlines()]
    artifacts = [row for row in records if row.get("reason") == "compiler-artifact"]

    def only_artifact(crate, name):
        expected = source / "crates" / crate / "Cargo.toml"
        found = [row for row in artifacts if row["target"]["name"] == name
                 and Path(row["manifest_path"]) == expected]
        if len(found) != 1:
            raise ValueError(f"expected one Cargo artifact for {name} at {expected}: got {len(found)}")
        return found[0]

    binary = only_artifact("wosy-cli", target)
    if binary["fresh"] or not binary["executable"]:
        raise ValueError(f"Cargo did not freshly emit {target} for {source}")
    for crate in ("wosy-compiler", "wosy-project", "wosy-syntax"):
        only_artifact(crate, crate.replace("-", "_"))
    for row in artifacts:
        if not row["package_id"].startswith("path+"):
            continue
        manifest = Path(row["manifest_path"])
        entry = Path(row["target"]["src_path"])
        if not manifest.is_relative_to(source) or not entry.is_relative_to(source):
            raise ValueError(f"Cargo selected a foreign local crate: {manifest}")
        if require_compiler and row["fresh"]:
            raise ValueError(f"Cargo did not compile local artifact {row['target']['name']} at {manifest}")
    output = Path(binary["executable"])
    if not output.is_file():
        raise ValueError(f"the selected Cargo executable does not exist: {output}")
    return output


if __name__ == "__main__":
    action, log, source, target, compiler = sys.argv
    if compiler not in {"yes", "no"}:
        raise ValueError("compiler evidence flag must be yes or no")
    print(verified_image(Path(log), Path(source).resolve(), target, compiler == "yes"))
