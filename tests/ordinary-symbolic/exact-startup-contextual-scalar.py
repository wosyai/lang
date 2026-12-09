"""A scoped scalar declaration must supply the real typed argument to a Boolean child."""
from pathlib import Path
import subprocess
import sys
import tempfile

cli=Path(sys.argv[1]).resolve()
manifest='''
[package]
name = "app"
default_target = "app"
source_root = "src"
[comments]
categories = []
[builders]
[runners]
[targets.app]
root = "src/main.w"
[targets.app.artifacts.main]
artifact = "RuntimeStdio"
[targets.app.artifacts.main.profiles.dev]
backend = "llvm"
output = "{output}"
builder = "never"
run_runner = "never"
[targets.app.profiles.dev]
main_artifact = "main"
'''
def report(code,label):
    return '{ .stdout = ""; .stderr = "'+label+'"; .code = '+str(code)+'; .files = []; }'

program = """%%start
 bool(i8) exactly = fn(entry) { if (entry == 3) { true } else { false } };
 unit(i8) evaluate = fn(input) {
   core.require(input >= -128, REPORT);
   CONTEXT
   bool matches = exactly(ARGUMENT);
   core.require(matches, REPORT);
 };
 evaluate(ENTRY);
 %%end
"""
variants = {
    "ordinary-argument": ("i8 core.context.count = input;", "input"),
    "contextual-argument": ("i8 core.context.count = input;", "core.context.count"),
    "contextual-literal": ("i8 core.context.count = 3;", "core.context.count"),
    "shadowed-context": (
        "i8 core.context.count = 4; if (input == 3) { i8 core.context.count = 3; "
        "bool inner = exactly(core.context.count); core.require(inner, INNER_REPORT); };",
        "core.context.count",
    ),
}
with tempfile.TemporaryDirectory(prefix="dev3-exact-lexical-context-") as work:
    root = Path(work)
    (root / "src").mkdir()
    for target in ("native", "wasm-wasip1"):
        (root / "wosy.toml").write_text(manifest.format(output=target))
        for variant, (context, argument) in variants.items():
            for entry in (3, 4):
                result = (0, b"") if variant == "contextual-literal" or (
                    entry == 3 and variant != "shadowed-context"
                ) else (160, b"CONTEXT-BOOL")
                text = program.replace("CONTEXT", context).replace("ARGUMENT", argument)
                text = text.replace("ENTRY", str(entry)).replace("INNER_REPORT", report(161, "SHADOWED-CONTEXT"))
                text = text.replace("REPORT", report(160, "CONTEXT-BOOL"))
                (root / "src" / "main.w").write_text(text)
                for scope in ("--main-flow-only", "--declared-package"):
                    for quota in ((), ("--all-errors",)):
                        proc = subprocess.run([cli, "check", scope, *quota], cwd=root,
                                              capture_output=True, timeout=15)
                        print(target, variant, entry, scope, quota, proc.returncode, flush=True)
                        assert (proc.returncode, proc.stderr) == result and not proc.stdout, proc
                        assert {str(f.relative_to(root)) for f in root.rglob("*")} == {
                            "src", "src/main.w", "wosy.toml"
                        }
