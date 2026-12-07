"""Expose metadata of the existing paired receipt in a disposable test build."""
import sys
from pathlib import Path

root = Path(sys.argv[1]).resolve()
if (root / ".git").exists():
    raise SystemExit("expected a disposable archive, not a Git checkout")
path = root / "crates/wosy-cli/src/installed_main_flow.rs"
source = path.read_text(encoding="utf-8")
line = '    if read::<String>(&mut inbox)?!="committed"{return Err("Check state was not committed".into())}'
assert source.count(line) == 1
observer = """
    if let Some(path) = std::env::var_os("WOSY_TEST_RECEIPT_PATH") {
        let event = (std::process::id(), offer.previous.is_some(), consumed, report_checkpoint_produced);
        let mut trace = std::fs::OpenOptions::new().append(true).create(true).open(path)
            .map_err(|error| error.to_string())?;
        send(&mut trace, &event)?;
    }
"""
send = "    send(channel,&Receipt{key:offer.key,consumed,checkpoint})?;"
assert source.count(send) == 1
source = source.replace(send, "    let report_checkpoint_produced = checkpoint.is_some();\n" + send)
path.write_text(source.replace(line, line + "\n" + observer), encoding="utf-8")
