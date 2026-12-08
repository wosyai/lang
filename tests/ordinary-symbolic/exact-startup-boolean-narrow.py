"""A real Boolean Narrow prunes its parent without inventing a return value."""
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
def state_report(code, label, selected, extra=""):
    return ('{ .stdout = ""; .stderr = "'+label+'"; .code = '+str(code)
            +'; .files = [{ .path = "state.json"; .state = '+selected+'; }'+extra+']; }')

real_boolean_narrow_helper = f"""
    bool(bool) gate = fn(flag) {{
        core.narrow(flag, {state_report(205,"BOOL-NARROW-PRESTATE","flag")});
        flag
    }};
"""
real_boolean_narrow_initializer = f"""%%start
    {real_boolean_narrow_helper}
    bool selected = gate(false);
    if (selected) {{ core.require(false, {report(206,"BOOL-NARROW-TRUE")}); }}
    else {{ core.require(false, {report(207,"BOOL-NARROW-FALSE")}); }};
    %%end"""
real_boolean_narrow_local = f"""%%start
    {real_boolean_narrow_helper}
    unit() startup = fn {{
        bool selected = gate(false);
        if (selected) {{ core.require(false, {report(206,"BOOL-NARROW-TRUE")}); }}
        else {{ core.require(false, {report(207,"BOOL-NARROW-FALSE")}); }};
    }};
    startup();
    %%end"""
real_boolean_narrow_nested = real_boolean_narrow_local.replace(
    "unit() startup", "bool(bool) forward = fn(flag) { bool value = gate(flag); value };\n    unit() startup",
).replace("bool selected = gate(false);", "bool selected = forward(false);")

real_boolean_narrow_module_chain = real_boolean_narrow_initializer.replace(
    "bool selected", "bool(bool) forward = fn(flag) { bool value = gate(flag); value };\n    bool selected",
).replace("bool selected = gate(false);", "bool selected = forward(false);")
def when_surviving_arm_is_valid(source):
    return source.replace("forward(false)", "forward(true)").replace(
        f'core.require(false, {report(206,"BOOL-NARROW-TRUE")})',
        f'core.require(true, {report(206,"BOOL-NARROW-TRUE")})',
    )

variants = {
  "module-chain-valid":(when_surviving_arm_is_valid(real_boolean_narrow_module_chain),0,b""),
  "nested-chain-valid":(when_surviving_arm_is_valid(real_boolean_narrow_nested),0,b""),
  "module-chain-pruned":(real_boolean_narrow_module_chain,205,b"BOOL-NARROW-PRESTATE"),
  "module-chain-returned":(real_boolean_narrow_module_chain.replace("forward(false)","forward(true)"),206,b"BOOL-NARROW-TRUE"),
  "initializer-pruned":(real_boolean_narrow_initializer,205,b"BOOL-NARROW-PRESTATE"),
  "initializer-returned":(real_boolean_narrow_initializer.replace("gate(false)","gate(true)"),206,b"BOOL-NARROW-TRUE"),
  "bound-pruned":(real_boolean_narrow_local,205,b"BOOL-NARROW-PRESTATE"),
  "bound-returned":(real_boolean_narrow_local.replace("gate(false)","gate(true)"),206,b"BOOL-NARROW-TRUE"),
  "nested-pruned":(real_boolean_narrow_nested,205,b"BOOL-NARROW-PRESTATE"),
  "nested-returned":(real_boolean_narrow_nested.replace("forward(false)","forward(true)"),206,b"BOOL-NARROW-TRUE"),
}
with tempfile.TemporaryDirectory(prefix="dev3-bool-narrow-") as work:
   r=Path(work);(r/"src").mkdir()
   for target in ("native","wasm-wasip1"):
    (r/"wosy.toml").write_text(manifest.format(output=target))
    for label,(body,code,stderr) in variants.items():
     (r/"src/main.w").write_text(body)
     for scope in ("--main-flow-only","--declared-package"):
      for quota in ((),("--all-errors",)):
       proc=subprocess.run([cli,"check",scope,*quota],cwd=r,capture_output=True,timeout=15)
       generated=r/".wosy/outputs/check/state.json"
       state=generated.read_bytes() if generated.exists() else None
       expected_state=b'{"type":{"kind":"bool"},"value":false}\n' if code==205 else None
       print(target,label,scope,quota,proc.returncode,proc.stderr,state,flush=True)
       assert (proc.returncode,proc.stderr,state) == (code,stderr,expected_state) and not proc.stdout, proc
       expected = {"src", "src/main.w", "wosy.toml"}
       if expected_state is not None:
        expected |= {".wosy", ".wosy/outputs", ".wosy/outputs/check", ".wosy/outputs/check/state.json"}
       assert {str(path.relative_to(r)) for path in r.rglob("*")} == expected
       if generated.exists():
        generated.unlink()
        for folder in generated.parents:
         if folder == r: break
         folder.rmdir()

# Retaining callable frames for a reached initializer cannot turn a genuinely
# dormant application declaration into a proved one.
dormant = f"""%%start
 bool(bool) leaf = fn(flag) {{ core.require(flag, {report(211,'DORMANT-OBLIGATION')}); flag }};
 bool(bool) forward = fn(flag) {{ bool selected = leaf(flag); selected }};
 %%end"""
with tempfile.TemporaryDirectory(prefix="dev3-dormant-chain-") as work:
    root = Path(work)
    (root / "src").mkdir()
    (root / "src" / "main.w").write_text(dormant)
    for target in ("native", "wasm-wasip1"):
        (root / "wosy.toml").write_text(manifest.format(output=target))
        for scope in ("--main-flow-only", "--declared-package"):
            for quota in ((), ("--all-errors",)):
                actual = subprocess.run([cli, "check", scope, *quota], cwd=root,
                                        capture_output=True, timeout=15)
                expected = (0, b"") if scope == "--main-flow-only" else (
                    211, b"DORMANT-OBLIGATION" * (2 if quota else 1),
                )
                print(target, "dormant", scope, quota, actual.returncode, flush=True)
                assert (actual.returncode, actual.stderr) == expected and not actual.stdout, actual
                assert {str(path.relative_to(root)) for path in root.rglob("*")} == {
                    "src", "src/main.w", "wosy.toml",
                }
