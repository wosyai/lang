"""A payload edit should refresh the authored CST but retain equal executable facts."""
import json
import os
from pathlib import Path
import subprocess
import tempfile

from shared_cst_witness import cli, configure

env = {name: value for name, value in os.environ.items() if name != "WOSY_INCREMENTAL"}


def check(root, main_flow, **fields):
    extra = ["--main-flow-only"] if main_flow else []
    result = subprocess.run([cli, "check", "app", "--profile", "dev", "--all-errors", *extra],
                            cwd=root, env={**env, **fields}, capture_output=True, timeout=45)
    return result.returncode, result.stdout, result.stderr


with tempfile.TemporaryDirectory(prefix="wosy-annotation-reuse-") as work:
    base = Path(work)
    for layout, output, main_flow in (("native", "native", True), ("wasm", "wasm-wasip1", True),
                                      ("native", "native", False), ("wasm", "wasm-wasip1", False)):
        project = base / f"{layout}-{main_flow}"
        configure(project, layout, output)
        config = project / "wosy.toml"
        config.write_text(config.read_text().replace('categories = []', 'categories = ["WHY"]'))
        entry = project / "src/child.w"
        query_events = base / "query.jsonl"
        file_events = base / "files.jsonl"
        seen = set()

        def invoke(note, expression):
            entry.write_text(f"%%start\n# WHY: {note}\ni32 number = {expression};\n%%end\n")
            result = check(project, main_flow,
                           WOSY_TEST_RECEIPT_PATH=str(query_events),
                           WOSY_TEST_AUTHORED_CST_RECEIPTS=str(file_events))
            if not query_events.exists() or not file_events.exists():
                raise AssertionError((layout, main_flow, note, expression, result))
            events = [json.loads(line) for line in query_events.read_text().splitlines()]
            trace = dict(map(json.loads, file_events.read_text().splitlines()))
            query_events.unlink()
            file_events.unlink()
            pids = {row[0] for row in events}
            assert len(pids) == 1 and pids.isdisjoint(seen), pids
            seen.update(pids)
            return result, [(kind, identifier) for _, kind, identifier in events], trace

        valid, invalid = (0, b"", b""), (51, b"changed", b"")
        result, first, files = invoke("prior", "5 + 7")
        assert result == valid and first and all(kind == "evaluated" for kind, _ in first), (result, first)
        assert files == {"src/main.w": False, "src/child.w": False}, files
        result, same, files = invoke("a longer annotation only", "5 + 7")
        assert result == valid and same == [("restored", identifier) for _, identifier in first], (result, same, first)
        assert files == {"src/main.w": True, "src/child.w": False}, files
        result, changed, files = invoke("a longer annotation only", "6 + 7")
        assert result == invalid and any(kind == "evaluated" for kind, _ in changed), (result, changed)
        assert files == {"src/main.w": True, "src/child.w": False}, files
        print(layout, "main-flow" if main_flow else "current-package", "annotation edit refreshed authored CST and retained executable Check queries", flush=True)
