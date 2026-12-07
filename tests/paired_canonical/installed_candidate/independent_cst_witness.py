"""Prove real installed no-Build cold/warm/edit reuse and reverse Build/Parse."""
import json
import os
from pathlib import Path
import subprocess
import tempfile

from shared_cst_witness import cli, configure, invoke_generation, same_as_cold

env = {k: v for k, v in os.environ.items() if k != "WOSY_INCREMENTAL"}

def public_parse(root):
    # Parse selects a target only. Build, Check, and Run select a profile.
    return subprocess.run([cli, "parse", "app"], cwd=root,
                          capture_output=True, timeout=45, env=env)

with tempfile.TemporaryDirectory(prefix="wosy-independent-cst-") as tmp:
    base = Path(tmp)
    for layout, output in (("native", "native"), ("wasm", "wasm-wasip1")):
        warm, cold = [base / f"{layout}-{kind}" for kind in ("warm", "cold")]
        for project in (warm, cold):
            configure(project, layout, output)
            (project/"src/dormant.w").write_text("%%start\ni32 dormant = 18;\n%%end\n")
        trace = base/"check.jsonl"
        names = {"src/main.w", "src/child.w", "src/dormant.w"}
        result, hits = same_as_cold(warm, cold, "dev", trace)
        assert result == (0,b"",b"") and hits == dict.fromkeys(names, False), (result, hits)
        result, hits = same_as_cold(warm, cold, "dev", trace)
        assert result == (0,b"",b"") and hits == dict.fromkeys(names, True), (result, hits)
        assert not (warm/".wosy/client.sqlite").exists(), "Check must not select a Build graph"
        if os.environ.get("WOSY_TEST_ALL_ERRORS"):
            complete, reused = same_as_cold(warm, cold, "dev", trace, "--all-errors")
            assert complete == (0,b"",b"") and reused == dict.fromkeys(names, True), (complete, reused)
        for project in (warm, cold):
            (project/"src/child.w").write_text("%%start\ni32 number = 6 + 7;\n%%end\n")
        expected = {name: name != "src/child.w" for name in names}
        result, hits = same_as_cold(warm, cold, "dev", trace)
        assert result == (51,b"changed",b"") and hits == expected, (result, hits)
        result, hits = same_as_cold(warm, cold, "dev", trace)
        assert result == (51,b"changed",b"") and hits == dict.fromkeys(names, True), (result, hits)
        for project in (warm, cold):
            (project/"src/child.w").write_text("%%start\ni32 number = 5 + 7;\n%%end\n")
        assert same_as_cold(warm, cold, "dev", trace)[0] == (0,b"",b"")
        print(layout, "independent Check cold/reopen/import outcomes passed", flush=True)
        parsed = public_parse(warm)
        assert parsed.returncode == 0, parsed
        invoke_generation(warm, "build")
        invoke_generation(warm, "run")
        manifest = warm/".wosy/artifacts/app/dev/main/incremental/artifact-manifest.json"
        before = manifest.read_bytes()
        output = Path(json.loads(before)["executable"]).read_bytes()
        for project in (warm, cold):
            (project/"src/dormant.w").write_text("%%start\ni32 dormant = 19;\n%%end\n")
        result, hits = same_as_cold(warm, cold, "dev", trace)
        assert result == (0,b"",b"") and hits == {name: name != "src/dormant.w" for name in names}, (result, hits)
        assert before == manifest.read_bytes() and output == Path(json.loads(before)["executable"]).read_bytes()
        print(layout, "independent Check cold/reopen/import/dormant scopes, then public Parse/Build/Run", flush=True)
