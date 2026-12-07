from pathlib import Path
import json, os, re, runpy, shutil, subprocess, sys, tempfile, time

tools = runpy.run_path(str(Path(__file__).resolve().parents[2] / "ordinary_incremental_tool_inputs.py"))
cli = Path(sys.argv[1]).resolve()

def invoke_generation(project, phase):
    env = dict(os.environ)
    env.pop("WOSY_INCREMENTAL", None)
    command = [cli, phase, "app", "--profile", "dev"]
    if phase == "build" and os.environ.get("WOSY_BUILD_SLOT"):
        command = [os.environ["WOSY_BUILD_SLOT"], "timeout", "--kill-after=5s", "90s", *command]
    deadline = None
    while True:
        result = subprocess.run(command, cwd=project, capture_output=True, timeout=900 if phase == "build" else 90, env=env)
        if phase != "build" or result.returncode != 73 or result.stdout or not re.fullmatch(
            rb"Shared build needs 1600 MiB free; found [0-9]+ MiB\.\n", result.stderr
        ):
            break
        if deadline is None:
            deadline = time.monotonic() + 180
            print("Build slot refused capacity; staged fixture binaries remain in current use", flush=True)
        if time.monotonic() >= deadline:
            break
        time.sleep(5)
    assert result.returncode == 0, (phase, result)


def same_as_cold(project, cold, profile, record, *extra):
    args = [cli, "check", "app", "--profile", profile, *extra]
    warm = subprocess.run(args, cwd=project, capture_output=True, timeout=40,
                          env={**os.environ, "WOSY_TEST_AUTHORED_CST_RECEIPTS": str(record)})
    # The reference has no Build and no retained Check from a previous case.
    state = cold / ".wosy"
    if state.exists():
        shutil.rmtree(state)
    independent = subprocess.run(args, cwd=cold, capture_output=True, timeout=40)
    actual = (warm.returncode, warm.stdout, warm.stderr)
    assert actual == (independent.returncode, independent.stdout, independent.stderr), (actual, independent)
    trace = {name: hit for name, hit in map(json.loads, record.read_text().splitlines())}
    record.unlink()
    return actual, trace

def configure(root, layout, output):
    tools["setup"](root, layout, output)
    manifest = root / "wosy.toml"
    manifest.write_text(manifest.read_text().replace('default_target = "app"', 'default_target = "app"\nsource_root = "src"').replace('root = "main.w"', 'root = "src/main.w"'))
    (root / "src").mkdir()
    (root / "main.w").unlink()
    (root / "src/main.w").write_text('''%%start
child = namespace accounted "child.w";
i32 signal = child.number + 1;
core.require(signal == 13, { .stdout = "changed"; .stderr = ""; .code = 51; .files = []; });
%%end
''')
    (root / "src/child.w").write_text("%%start\ni32 number = 5 + 7;\n%%end\n")

if __name__ == "__main__":
    with tempfile.TemporaryDirectory(prefix="wosy-build-check-cst-") as work:
        base = Path(work)
        for layout, output in (("native", "native"), ("wasm", "wasm-wasip1")):
            project, cold = [base / f"{layout}-{key}" for key in ("built", "cold")]
            configure(project, layout, output)
            configure(cold, layout, output)
            missing = subprocess.run([cli, "run", "app", "--profile", "dev"], cwd=project,
                capture_output=True, timeout=30, env={k: v for k, v in os.environ.items() if k != "WOSY_INCREMENTAL"})
            assert missing.returncode == 1 and b"no selected build artifact" in missing.stderr, missing
            assert not (project / "run-ledger").exists()
            invoke_generation(project, "build")
            invoke_generation(project, "run")
            manifest = project / ".wosy/artifacts/app/dev/main/incremental/artifact-manifest.json"
            saved_manifest = manifest.read_bytes()
            artifact = Path(json.loads(saved_manifest)["executable"])
            saved_artifact = artifact.read_bytes()
            parse = subprocess.run([cli,"parse","app"], cwd=project, capture_output=True, timeout=40,
                                   env={k: v for k, v in os.environ.items() if k != "WOSY_INCREMENTAL"})
            assert parse.returncode == 0, parse
            record = base / "authored.jsonl"
            assert same_as_cold(project, cold, "dev", record) == ((0,b"",b""), {"src/main.w": True, "src/child.w": True})
            for tree in (project, cold):
                (tree / "src/child.w").write_text("%%start\ni32 number = 6 + 7;\n%%end\n")
            result, trace = same_as_cold(project, cold, "dev", record)
            assert result == (51,b"changed",b"") and trace == {"src/main.w": True, "src/child.w": False}, (result, trace)
            # Configuration is a parser input even if this fixture contains
            # no comments. Old authored trees cannot cross the policy choice.
            manifests = {tree/"wosy.toml": (tree/"wosy.toml").read_text() for tree in (project,cold)}
            for path,text in manifests.items():
                marker = "categories = []"
                assert text.count(marker) == 1
                path.write_text(text.replace(marker, 'categories = ["WHY"]'))
            result, trace = same_as_cold(project, cold, "dev", record)
            assert result == (51,b"changed",b"") and trace == {"src/main.w": False, "src/child.w": False}, (result,trace)
            for path,text in manifests.items():
                path.write_text(text)
            for tree in (project,cold):
                (tree/"src/child.w").write_text("%%start\ni32 number = 5 + 7;\n%%end\n")
            assert same_as_cold(project,cold,"dev",record) == ((0,b"",b""), {"src/main.w": True,"src/child.w": True})
            assert saved_manifest == manifest.read_bytes() and saved_artifact == artifact.read_bytes()
            print(layout, "Build CSTs used in public bounded Check; imported edit and parser policy invalidated exact inputs; selected output unchanged")
