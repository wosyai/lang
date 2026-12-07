"""Exercise the installed, one-command dependency publication and retained queries."""
from pathlib import Path
import json
import os
import subprocess
import sys
import tempfile

cli = Path(sys.argv[1]).resolve()


def manifest(package, target, profile, output, dependencies):
    return f'''[package]
name = "{package}"
default_target = "{target}"
source_root = "src"
[comments]
categories = []
[builders]
[runners]
[targets.{target}]
root = "src/primary.w"
default_profile = "{profile}"
[targets.{target}.artifacts.main]
artifact = "RuntimeStdio"
[targets.{target}.artifacts.main.profiles.{profile}]
backend = "llvm"
output = "{output}"
builder = "never"
run_runner = "never"
[targets.{target}.profiles.{profile}]
main_artifact = "main"
''' + "".join(f'\n[dependencies.{alias}]\npath = "{path}"\n' for alias, path in dependencies)


def body(label, code, value=12):
    return f'''%%start
i32 answer = 5 + {value - 5};
core.require(answer == 0, {{ .stdout = "{label}"; .stderr = ""; .code = {code}; .files = []; }});
%%end
'''


with tempfile.TemporaryDirectory(prefix="wosy-installed-owner-roster-") as isolated:
    for root_layout, child_layout in [("native", "wasm-wasip1"), ("wasm-wasip1", "native")]:
        scratch = Path(isolated) / root_layout
        root = scratch / "entry"
        query_trace = scratch / "query.jsonl"
        authored_trace = scratch / "authored.jsonl"
        env = {**os.environ, "WOSY_TEST_RECEIPT_PATH": str(query_trace), "WOSY_TEST_AUTHORED_CST_RECEIPTS": str(authored_trace)}
        for key in ("WOSY_INCREMENTAL", "WOSY_INSTALLED_INCREMENTAL_PIPELINE"):
            env.pop(key, None)
        owners = [
            (root, "app", "main", "dev", root_layout, [("a", "a"), ("b", "b")], 0),
            (root/"a", "a", "own_a", "checked", child_layout, [("leaf", "../leaf")], 4),
            (root/"b", "b", "own_b", "nativecheck", root_layout, [("leaf", "../leaf")], 5),
            (root/"leaf", "leaf", "own_leaf", "leafcheck", child_layout, [], 6),
        ]
        files = {}
        for directory, name, target, profile, layout, dependencies, code in owners:
            (directory/"src").mkdir(parents=True)
            (directory/"wosy.toml").write_text(manifest(name, target, profile, layout, dependencies))
            source = directory/"src/primary.w"
            source.write_text(body(name, code))
            files[name] = source

        def call(*flags):
            result = subprocess.run([cli, "check", "--profile", "dev", "--dependencies", *flags],
                                    cwd=root, env=env, capture_output=True, timeout=60)
            queries = [list(row)[1:] for row in map(json.loads, query_trace.read_text().splitlines())] if query_trace.exists() else []
            authored = [list(row) for row in map(json.loads, authored_trace.read_text().splitlines())] if authored_trace.exists() else []
            query_trace.unlink(missing_ok=True)
            authored_trace.unlink(missing_ok=True)
            return (result.returncode, result.stdout, result.stderr), queries, authored

        cold, first, cst1 = call("--all-errors")
        warm, second, cst2 = call("--all-errors")
        assert cold == warm == (4, b"appableaf", b""), (cold, warm)
        assert len(first) == 4 and all(kind == "evaluated" for kind, _ in first), first
        assert second == [["restored", identity] for _, identity in first], second
        assert cst1 == [["src/primary.w", False]] * 4 and cst2 == [["src/primary.w", True]] * 4, (cst1, cst2)
        for scope in ((), ("--main-flow-only",)):
            for cap, expected in [(1, (0, b"app", b"")), (2, (4, b"appa", b"")), (8, (4, b"appableaf", b""))]:
                result, _, _ = call(*scope, "--max-errors", str(cap))
                assert result == expected, (scope, cap, result)
        files["leaf"].write_text(body("leaf", 6, 13))
        changed, queries, files_changed = call("--all-errors")
        assert changed == cold and queries[:3] == second[:3] and queries[-1][0] == "evaluated", (changed, queries)
        assert files_changed == [["src/primary.w", True]] * 3 + [["src/primary.w", False]], files_changed
        files["leaf"].write_text("%%start u8 bad = true; %%end")
        failure, _, _ = call("--max-errors", "1")
        assert failure[0] != 0 and failure[1] == b"" and b"leaf" in failure[2], failure
        assert not (root/".wosy/artifacts").exists()
        print(root_layout, "installed dependency scopes, exact query reuse, shared clipping and late failure passed", flush=True)
