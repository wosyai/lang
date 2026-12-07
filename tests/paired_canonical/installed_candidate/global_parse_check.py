"""Prove ordinary Parse and Check use one isolated Linux user-cache daemon."""
import json
import os
from pathlib import Path
import socket
import struct
import subprocess
import tempfile
import time

from shared_cst_witness import cli, configure


with tempfile.TemporaryDirectory(prefix="wc-", dir="/tmp") as path:
    directory = Path(path)
    cache = directory / "cache"
    endpoint = cache / "wosy" / "daemon-v1" / "wosy.sock"
    graph = endpoint.parent / "graph"
    env = {**os.environ, "XDG_CACHE_HOME": str(cache), "WOSY_TEST_USER_DAEMON": "1"}
    for key in ("WOSY_INCREMENTAL", "WOSY_INSTALLED_INCREMENTAL_PIPELINE"):
        env.pop(key, None)

    def daemon_peer():
        with socket.socket(socket.AF_UNIX, socket.SOCK_STREAM) as connection:
            connection.settimeout(2)
            connection.connect(str(endpoint))
            return struct.unpack("3i", connection.getsockopt(socket.SOL_SOCKET, socket.SO_PEERCRED, 12))[0]

    owner = cli.parent.parent / "libexec/wosy-main-flow-owner"
    daemon = subprocess.Popen([owner, "local-compiler-daemon"], env=env, stdin=subprocess.DEVNULL,
                              stdout=subprocess.DEVNULL, stderr=subprocess.PIPE)
    try:
        end = time.monotonic() + 8
        while True:
            try:
                assert daemon_peer() == daemon.pid
                break
            except (FileNotFoundError, ConnectionRefusedError):
                if daemon.poll() is not None or time.monotonic() >= end:
                    raise RuntimeError(("isolated retained daemon failed to start", daemon.poll()))
                time.sleep(.02)

        def invoke(project, *args, **fields):
            result = subprocess.run([cli, *args], env={**env, **fields}, cwd=project,
                                    capture_output=True, timeout=60)
            assert result.returncode == 0, result

        for name, output in [("native", "native"), ("wasm", "wasm-wasip1")]:
            project = directory / f"{name}-workspace"
            configure(project, name, output)
            invoke(project, "parse", "app")
            artifact = project / ".wosy/cst/current.json"
            existing = artifact.read_bytes()
            trace = directory / f"{name}.jsonl"
            for expected in [{"src/main.w": True, "src/child.w": False},
                             {"src/main.w": True, "src/child.w": True}]:
                invoke(project, "check", "app", "--profile", "dev",
                       WOSY_TEST_AUTHORED_CST_RECEIPTS=str(trace))
                assert dict(map(json.loads, trace.read_text().splitlines())) == expected
                trace.unlink()
            assert not (project/".wosy/client.sqlite").exists()
            assert not (project/".wosy/incremental-daemon").exists()
            assert not (project/".wosy/artifacts").exists()
            assert artifact.read_bytes() == existing
            assert graph.is_dir() and daemon_peer() == daemon.pid and daemon.poll() is None
            print(name, "ordinary Parse and Check consumed the same persistent installed WOSY owner", flush=True)
    finally:
        daemon.terminate()
        try:
            daemon.communicate(timeout=10)
        except subprocess.TimeoutExpired:
            daemon.kill()
            daemon.communicate(timeout=10)
