"""Exercise the retained package with no instrumented runtime selection."""
import hashlib
import json
import os
import socket
import struct
import time
from pathlib import Path
import subprocess
import tempfile

from shared_cst_witness import cli, configure, tools


def binary_stamp(artifact, layout):
    executable = Path(artifact["executable"])
    identity = executable.stat()
    body = executable.read_bytes()
    assert body.startswith(b"\x7fELF" if layout == "native" else b"\0asm")
    return identity.st_dev, identity.st_ino, identity.st_mtime_ns, hashlib.sha256(body).hexdigest()


def count_builds(project):
    return len((project / "build-ledger").read_text().splitlines())


def selected_named_pin(project, env):
    prefix = b"named retained-before-restart app dev "
    lines = [line for line in invoke(project, env, "cache", "list").stdout.splitlines()
             if line.startswith(prefix)]
    if not lines:
        return None
    assert len(lines) == 1
    identity = lines[0][len(prefix):]
    assert len(identity) == 64 and bytes.fromhex(identity.decode())
    return identity


def invoke(project, env, *args, expected=0):
    command = [cli, *args]
    if args[0] == "build":
        command.insert(0, os.environ["WOSY_BUILD_SLOT"])
    result = subprocess.run(command, cwd=project, env=env, capture_output=True,
                            timeout=900 if args[0] == "build" else 60)
    assert result.returncode == expected, (command, result)
    return result


def current(project):
    roster = project / ".wosy/artifacts/app/dev/named-rosters"
    pointer = json.loads((roster / "current-artifact-roster.json").read_bytes())
    path = roster / pointer["generation"] / pointer["members"]["main"]
    return path, json.loads(path.read_bytes())


def stop_owner(process):
    process.terminate()
    try:
        process.communicate(timeout=10)
    except subprocess.TimeoutExpired:
        process.kill()
        process.communicate(timeout=10)


def start_owned_daemon(owner, env, endpoint):
    # Qualify precisely the installed sibling. Do not remove the stale
    # socket or manufacture its readiness when recovering a prior daemon.
    manager = subprocess.Popen([owner, "local-compiler-daemon"], env=env,
                               stdin=subprocess.DEVNULL, stdout=subprocess.DEVNULL, stderr=subprocess.PIPE)
    try:
        until = time.monotonic() + 8
        while True:
            try:
                with socket.socket(socket.AF_UNIX, socket.SOCK_STREAM) as connection:
                    connection.settimeout(2)
                    connection.connect(str(endpoint))
                    peer = struct.unpack("3i", connection.getsockopt(socket.SOL_SOCKET, socket.SO_PEERCRED, 12))[0]
                    assert peer == manager.pid, "the test did not start its isolated packaged owner"
                    return manager
            except (FileNotFoundError, ConnectionRefusedError):
                if manager.poll() is not None or time.monotonic() >= until:
                    raise RuntimeError("isolated packaged owner did not become ready")
                time.sleep(.02)
    except BaseException:
        stop_owner(manager)
        raise


with tempfile.TemporaryDirectory(prefix="wosy-public-retained-", dir="/tmp") as path:
    isolated = Path(path)
    env = {key: value for key, value in os.environ.items() if not key.startswith("WOSY_TEST_")
           and key not in ("WOSY_INCREMENTAL", "WOSY_INSTALLED_INCREMENTAL_PIPELINE")}
    env["XDG_CACHE_HOME"] = str(isolated / "cache")
    owner = cli.parent.parent / "libexec/wosy-main-flow-owner"
    endpoint = isolated / "cache/wosy/daemon-v1/wosy.sock"
    manager = start_owned_daemon(owner, env, endpoint)
    try:
        for layout, output in (("native", "native"), ("wasm", "wasm-wasip1")):
            project = isolated / layout
            configure(project, layout, output)
            build = project / "fixture-builder"
            build.write_text("#!/usr/bin/env -S python3 -I\n" + tools["BUILD_RECIPE"])
            build.chmod(0o700)
            manifest = project / "wosy.toml"
            configuration = manifest.read_text()
            configuration = configuration.replace('command = ["python3", "builder.py"]', 'command = ["./fixture-builder"]')
            configuration = configuration.replace(f'args = ["{layout}", "alpha"]', f'args = ["{layout}", "before"]')
            configuration += """
[scripts.inspect]
output_dir = "inspect_reports"
steps = [
    { id = "parse", command = "parse", target = "app" },
    { id = "check", command = "check", target = "app", profile = "dev" },
]
"""
            manifest.write_text(configuration)
            invoke(project, env, "references", "sync")
            references = project / "references/wosy"
            installed_reference = json.loads((references / "manifest.json").read_bytes())
            assert installed_reference["compiler_version"]
            assert len(installed_reference["language_version"]) == 64
            assert (references / "lowering").is_dir()
            assert (references / "manifest.json").stat().st_mode & 0o222 == 0
            invoke(project, env, "parse", "app")
            invoke(project, env, "check", "app", "--profile", "dev")
            missing = invoke(project, env, "run", "app", "--profile", "dev", expected=1)
            assert b"no selected build artifact" in missing.stderr and not (project / "run-ledger").exists()
            invoke(project, env, "build", "app", "--profile", "dev")
            invoke(project, env, "run", "app", "--profile", "dev")
            first_path, first = current(project)
            initial_binary = binary_stamp(first, layout)
            invoke(project, env, "inspect")
            manifest.write_text(configuration.replace('output_dir = "inspect_reports"', 'output_dir = "alternate_reports"'))
            invoke(project, env, "inspect")
            invoke(project, env, "check", "app", "--profile", "dev")
            assert current(project) == (first_path, first)
            invoke(project, env, "build", "app", "--profile", "dev")
            assert current(project) == (first_path, first)
            assert count_builds(project) == 1
            assert binary_stamp(current(project)[1], layout) == initial_binary
            manifest.write_text(configuration.replace(f'args = ["{layout}", "before"]', f'args = ["{layout}", "after"]'))
            invoke(project, env, "build", "app", "--profile", "dev")
            next_path, selected = current(project)
            assert first_path != next_path and first["executable"] == selected["executable"]
            assert first["identity"]["runner_identity"] != selected["identity"]["runner_identity"]
            assert count_builds(project) == 1
            assert binary_stamp(current(project)[1], layout) == initial_binary
            invoke(project, env, "run", "app", "--profile", "dev")
            assert tools["read_ledger"](project, "run-ledger") == [["runner-v1", "before"], ["runner-v1", "after"]]
            invoke(project, env, "cache", "pin", "retained-before-restart")
            pinned = selected_named_pin(project, env)
            assert pinned is not None

            # Installed Linux CLI processes now exercise a fresh daemon PID
            # against the same durable graph and client catalogue. Neither
            # Check nor a warm Build may replace the published executable.
            prior_pid = manager.pid
            stop_owner(manager)
            manager = start_owned_daemon(owner, env, endpoint)
            assert manager.pid != prior_pid
            assert selected_named_pin(project, env) == pinned
            invoke(project, env, "parse", "app")
            invoke(project, env, "check", "app", "--profile", "dev")
            invoke(project, env, "build", "app", "--profile", "dev")
            assert current(project) == (next_path, selected)
            assert count_builds(project) == 1
            assert binary_stamp(current(project)[1], layout) == initial_binary
            invoke(project, env, "run", "app", "--profile", "dev")
            assert tools["read_ledger"](project, "run-ledger") == [["runner-v1", "before"], ["runner-v1", "after"], ["runner-v1", "after"]]
            assert selected_named_pin(project, env) == pinned
            invoke(project, env, "cache", "unpin", "retained-before-restart")
            assert selected_named_pin(project, env) is None
            assert not (project / ".wosy/incremental-daemon").exists()
            graph = isolated / "cache/wosy/daemon-v1/graph"
            assert graph.is_dir() and manager.poll() is None

            # Only this fixture owns both graph directories. Temporarily put
            # the cache aside to model daemon cache loss, retaining all of
            # the project SQLite, authored CST, and selected binary state.
            stop_owner(manager)
            graph.rename(isolated / f"retired-test-graph-{layout}")
            assert not graph.exists()
            manager = start_owned_daemon(owner, env, endpoint)
            assert graph.is_dir()
            invoke(project, env, "check", "app", "--profile", "dev")
            invoke(project, env, "build", "app", "--profile", "dev")
            assert current(project) == (next_path, selected)
            assert count_builds(project) == 1 and binary_stamp(current(project)[1], layout) == initial_binary
            invoke(project, env, "run", "app", "--profile", "dev")
            assert tools["read_ledger"](project, "run-ledger") == [
                ["runner-v1", "before"], ["runner-v1", "after"], ["runner-v1", "after"], ["runner-v1", "after"]]
            print(layout, "packaged Parse/Build/Check/Run recovered through the retained owner without rebuilding equal binary")
            report_source = """%%start
core.require(false, { .stdout = ""; .stderr = ""; .code = 41; .files = [{ .path = "logs/report.txt"; .text = "original"; }]; });
%%end
"""
            (project / "src/main.w").write_text(report_source)
            invoke(project, env, "inspect", expected=1)
            report = project / ".wosy/outputs/inspect_reports/logs/report.txt"
            assert report.read_bytes() == b"original"
            original_report_inode = report.stat().st_ino
            invoke(project, env, "inspect", expected=1)
            assert report.stat().st_ino == original_report_inode
            (project / "src/main.w").write_text(report_source.replace("original", "changed"))
            invoke(project, env, "inspect", expected=1)
            assert report.read_bytes() == b"changed"
            assert list(report.parent.iterdir()) == [report]
            assert count_builds(project) == 1
    finally:
        stop_owner(manager)
