"""Validate that ordinary Parse supplies authored input to the first real Check."""
import os
from pathlib import Path
import subprocess
import tempfile

from shared_cst_witness import cli, configure, same_as_cold

env = {name: value for name, value in os.environ.items() if name != "WOSY_INCREMENTAL"}


def parse(root):
    return subprocess.run([cli, "parse", "app"], cwd=root, env=env, capture_output=True, timeout=45)


with tempfile.TemporaryDirectory(prefix="wosy-parse-check-") as work:
    base = Path(work)
    for layout, output in (("native", "native"), ("wasm", "wasm-wasip1")):
        warm, cold = (base / f"{layout}-{role}" for role in ("parsed", "cold"))
        for project in (warm, cold):
            configure(project, layout, output)
        parsed = parse(warm)
        assert parsed.returncode == 0, parsed
        view = warm / ".wosy/cst/current.json"
        authored = view.read_bytes()
        record = base / "check.jsonl"
        result, hits = same_as_cold(warm, cold, "dev", record)
        assert result == (0, b"", b"") and hits == {"src/main.w": True, "src/child.w": False}, (result, hits)
        result, hits = same_as_cold(warm, cold, "dev", record)
        assert result == (0, b"", b"") and hits == {"src/main.w": True, "src/child.w": True}, (result, hits)
        assert not (warm / ".wosy/client.sqlite").exists(), "Parse or Check unexpectedly selected a Build"
        assert view.read_bytes() == authored, "Check unexpectedly rewrote tool-facing Parse output"
        print(layout, "ordinary Parse retained its exact entry for the first Check without selecting Build", flush=True)
