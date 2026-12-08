"""Exercise the retained package with no instrumented runtime selection."""
import json
import os
import socket
import struct
import time
from pathlib import Path
import subprocess
import tempfile

from shared_cst_witness import cli, configure


BUILDER = """#!/bin/sh
set -eu
test -s "$1"
test -s "$3"
test -s "$4"
printf 'built\\n' >> builder-count
printf '#!/bin/sh\\nexit 0\\n' > "$2/main"
chmod 700 "$2/main"
"""
RUNNER = """
import json
from pathlib import Path
import subprocess
import sys

mode, path = sys.argv[1:]
manifest = json.loads(Path(path).read_bytes())
assert json.loads(manifest["identity"]["runner_identity"])["args"] == [mode]
assert subprocess.run([manifest["executable"]], check=True).returncode == 0
Path("runner-count").open("a").write(mode + "\\n")
"""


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
            build.write_text(BUILDER)
            build.chmod(0o700)
            (project / "runner.py").write_text(RUNNER)
            manifest = project / "wosy.toml"
            configuration = manifest.read_text()
            configuration = configuration.replace('command = ["python3", "builder.py"]', 'command = ["./fixture-builder"]')
            configuration = configuration.replace(f'args = ["{layout}", "-O0"]', 'args = []')
            configuration = configuration.replace(f'args = ["{layout}", "alpha"]', 'args = ["before"]')
            manifest.write_text(configuration)
            invoke(project, env, "parse", "app")
            invoke(project, env, "check", "app", "--profile", "dev")
            missing = invoke(project, env, "run", "app", "--profile", "dev", expected=1)
            assert b"no selected build artifact" in missing.stderr and not (project / "runner-count").exists()
            invoke(project, env, "build", "app", "--profile", "dev")
            invoke(project, env, "run", "app", "--profile", "dev")
            first_path, first = current(project)
            invoke(project, env, "check", "app", "--profile", "dev")
            assert current(project) == (first_path, first)
            invoke(project, env, "build", "app", "--profile", "dev")
            assert current(project) == (first_path, first)
            assert (project / "builder-count").read_text() == "built\n"
            manifest.write_text(configuration.replace('args = ["before"]', 'args = ["after"]'))
            invoke(project, env, "build", "app", "--profile", "dev")
            next_path, selected = current(project)
            assert first_path != next_path and first["executable"] == selected["executable"]
            assert first["identity"]["runner_identity"] != selected["identity"]["runner_identity"]
            assert (project / "builder-count").read_text() == "built\n"
            invoke(project, env, "run", "app", "--profile", "dev")
            assert (project / "runner-count").read_text() == "before\nafter\n"

            # Installed Linux CLI processes now exercise a fresh daemon PID
            # against the same durable graph and client catalogue. Neither
            # Check nor a warm Build may replace the published executable.
            prior_pid = manager.pid
            stop_owner(manager)
            manager = start_owned_daemon(owner, env, endpoint)
            assert manager.pid != prior_pid
            invoke(project, env, "parse", "app")
            invoke(project, env, "check", "app", "--profile", "dev")
            invoke(project, env, "build", "app", "--profile", "dev")
            assert current(project) == (next_path, selected)
            assert (project / "builder-count").read_text() == "built\n"
            invoke(project, env, "run", "app", "--profile", "dev")
            assert (project / "runner-count").read_text() == "before\nafter\nafter\n"
            assert not (project / ".wosy/incremental-daemon").exists()
            assert (isolated / "cache/wosy/daemon-v1/graph").is_dir() and manager.poll() is None
            print(layout, "packaged Parse/Build/Check/Run selected its retained owner with no fixture switch")
    finally:
        stop_owner(manager)
