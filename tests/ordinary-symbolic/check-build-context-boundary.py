"""Check an actual and opaque alternate symbolic entry without changing an ordinary artifact."""
from pathlib import Path
import hashlib
import json
import shutil
import subprocess
import sys
import tempfile

cli = Path(sys.argv[1]).resolve(strict=True)
build_slot = Path(sys.argv[2]).resolve(strict=True)
fixtures = Path(__file__).resolve().parent.parent / "fixtures"
source = """%%start
unit(u8) audit = fn(initial) {
    core.narrow(initial<=252,{.stdout="";.stderr="INPUT-DOMAIN";.code=78;.files=[];});
    u8 core.context.amount = initial;
    u8 original = core.context.amount;
    core.context.amount = core.context.amount + 3;
    u8 current = core.context.amount;
    if (current != original + 3) { core.system_panic(); };
    core.require(current == original, {.stdout="";.stderr="CHECK-ONLY";.code=76;.files=[];});
};
audit(9);
%%end
"""
for output, template in (
    ("native", fixtures / "build/scalar_integer_literal_negative_boundaries/project"),
    ("wasm-wasip1", fixtures / "runtime_stdio/project"),
):
    with tempfile.TemporaryDirectory(prefix="wosy-check-build-context-boundary-") as directory:
        root = Path(directory)
        (root / "src").mkdir()
        shutil.copytree(template / "scripts", root / "scripts")
        manifest = root / "wosy.toml"
        config = (template / "wosy.toml").read_text().replace('[dependencies.std]\npath = "stdlib"\n', "")
        if "source_root =" not in config:
            config = config.replace('[package]\n','[package]\nsource_root = "src"\n',1)
        manifest.write_text(config)
        (root / "src/main.w").write_text(source)
        checked = subprocess.run([cli, "check"], cwd=root, capture_output=True, timeout=30)
        assert (checked.returncode, checked.stdout, checked.stderr) == (76, b"", b"CHECK-ONLY"), (output, checked)
        assert not list(root.rglob("artifact-manifest.json")), output
        built = subprocess.run([build_slot, "dev3-integrated", "--", cli, "build"],
                               cwd=root, capture_output=True, timeout=900)
        assert built.returncode == 0, (output, built)
        manifest_path, = root.rglob("artifact-manifest.json")
        published = manifest_path.read_bytes()
        executable = Path(json.loads(published)["executable"]).resolve(strict=True)
        assert executable.is_relative_to(root.resolve()), (output, executable)
        executable_hash = hashlib.sha256(executable.read_bytes()).digest()
        checked_again = subprocess.run([cli, "check", "--all-errors"], cwd=root, capture_output=True, timeout=30)
        assert (checked_again.returncode, checked_again.stdout, checked_again.stderr) == (76, b"", b"CHECK-ONLYCHECK-ONLY"), (output, checked_again)
        assert manifest_path.read_bytes() == published, output
        assert hashlib.sha256(executable.read_bytes()).digest() == executable_hash, output
        ran = subprocess.run([cli, "run"], cwd=root, capture_output=True, timeout=30)
        assert (ran.returncode, ran.stdout, ran.stderr) == (0, b"", b""), (output, ran)
        print(output, "Check rejects independently; Build/Run preserve ordinary contextual writes", flush=True)
