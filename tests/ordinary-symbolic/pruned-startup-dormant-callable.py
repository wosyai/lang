"""An empty startup must not replace independently callable roots with PASS."""
from pathlib import Path
import subprocess
import sys
import tempfile

cli = Path(sys.argv[1]).resolve()
manifest = '''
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

def report(code, label, path=None, selection=None):
    files = "[]" if path is None else f'[{{ .path = "{path}"; .state = {selection}; }}]'
    return f'{{ .stdout = ""; .stderr = "{label}"; .code = {code}; .files = {files}; }}'

dormant = f"""
    i8(i8) dormant = fn(input) {{
        core.require(input >= 0, {report(195, "DORMANT", "leaf.json", "input")});
        input
    }};
"""
unit_dormant = f"""
    unit(i8) dormant = fn(input) {{
        core.require(input >= 0, {report(195, "DORMANT", "leaf.json", "input")});
    }};
"""
unit_relay = f"""
    unit(i8) helper = fn(input) {{
        core.require(input >= 0, {report(195, "HELPER")});
    }};
    unit(i8) dormant = fn(input) {{
        helper(input);
    }};
"""
root_prune = f"""%%start
    {dormant}
    core.narrow(false, {report(194, "FIRST-PRUNE")});
%%end"""
nested_prune = f"""%%start
    {dormant}
    unit(i8) check_startup = fn(input) {{
        core.narrow(input >= 0, {report(194, "FIRST-PRUNE", "first.json", "input")});
    }};
    check_startup(-3);
%%end"""
through_helper = f"""
    i8(i8) helper = fn(input) {{
        input
    }};
    i8(i8) dormant = fn(input) {{
        i8 answer = helper(input);
        core.require(answer >= 0, {report(195, "DORMANT", "leaf.json", "answer")});
        answer
    }};
"""

symbolic_contextual_bool = f"""%%start
    unit(bool) inspect = fn(input) {{
        bool core.context.ready = input;
        bool prior = core.context.ready;
        if (prior) {{
            bool core.context.ready = core.context.ready;
            core.context.ready = false;
            core.require(core.context.ready, {report(220, "INNER-FALSE", "inner.json", "core.context.ready")});
            core.require(prior, {report(223,"LOST-ALIAS")});
            core.context.ready = prior;
            core.require(core.context.ready, {report(224,"LOST-WRITE")});
            core.context.ready = false;
        }} else {{
            core.require(!core.context.ready, {report(222,"WRONG-PREIMAGE")});
        }};
        core.require(!core.context.ready, {report(221, "OUTER-TRUE", "outer.json", "core.context.ready")});
    }};
    %%end"""
contextual_counter = f"""%%start
    unit(u8) debit = fn(initial) {{
        core.narrow(initial == 1 || initial == 3, {report(1,"PRUNE")});
        u8 core.context.remaining = initial;
        u8 previous = core.context.remaining;
        core.context.remaining = core.context.remaining - 1;
        u8 current = core.context.remaining;
        if (current == 2) {{
            core.require(previous == 3 && initial == 3, {report(61,"LOST-PREIMAGE")});
            core.require(false, {{ .stdout = ""; .stderr = "COUNTER-DEBIT"; .code = 63; .files = [
                {{ .path = "old.json"; .state = previous; }},
                {{ .path = "new.json"; .state = core.context.remaining; }}
            ]; }});
        }} else {{
            core.require(current == 0 && previous == 1 && initial == 1, {report(59,"WRONG-DEBIT")});
        }};
    }};
    %%end"""

leaf = b'{"type":{"kind":"i8"},"value":{"kind":"range","minimum":-128,"maximum":-1}}\n'
first = b'{"type":{"kind":"i8"},"value":-3}\n'
inner = b'{"type":{"kind":"bool"},"value":false}\n'
outer = b'{"type":{"kind":"bool"},"value":true}\n'
old = b'{"type":{"kind":"u8"},"value":3}\n'
new = b'{"type":{"kind":"u8"},"value":2}\n'
def pruned(body):
    return body.replace("%%end", f'core.narrow(false, {report(194, "FIRST-PRUNE")});\n%%end')

float_order = f"""
    unit(f32, f32) dormant = fn(left, right) {{
        if (left < right) {{
            core.require(left <= right, {report(196, "IMPOSSIBLE")});
        }} else {{
            core.require(left < right, {report(195, "FLOAT")});
        }};
    }};
"""
float_reflection = f"""
    f64(f64) mirror = fn(value) {{ -value }};
    unit(f64, f64) dormant = fn(left, right) {{
        f64 opposite = mirror(left);
        core.require(opposite == -left, {report(196, "LOST-IDENTITY")});
        core.require(opposite < right, {report(195, "FLOAT")});
    }};
"""
future_float_score = f"""
    f64(i8) dormant = fn(input) {{
        core.require(input >= 0, {report(195, "SCORE", "leaf.json", "input")});
        if (input < 10) {{ 1.0 }} else {{ -1.0 }}
    }};
"""

variants = (
    (root_prune, {}, [(b"DORMANT", {"leaf.json": leaf})]),
    (nested_prune, {"first.json": first}, [(b"DORMANT", {"leaf.json": leaf})]),
    (root_prune.replace(dormant, through_helper), {}, [(b"DORMANT", {"leaf.json": leaf})]),
    (root_prune.replace(dormant, unit_dormant), {}, [(b"DORMANT", {"leaf.json": leaf})]),
    (root_prune.replace(dormant, unit_relay), {}, [(b"HELPER", {})]),
    (pruned(symbolic_contextual_bool), {}, [
        (b"INNER-FALSE", {"inner.json": inner}), (b"OUTER-TRUE", {"outer.json": outer}),
    ]),
    (pruned(contextual_counter), {}, [(b"COUNTER-DEBIT", {"old.json": old, "new.json": new})]),
    (root_prune.replace(dormant, float_order), {}, [(b"FLOAT", {})]),
    (root_prune.replace(dormant, float_reflection), {}, [(b"FLOAT", {})]),
    (root_prune.replace(dormant, future_float_score), {}, [(b"SCORE", {"leaf.json": leaf})]),
)
count = 0
with tempfile.TemporaryDirectory(prefix="dev3-pruned-startup-dormant-") as path:
    root = Path(path)
    (root / "src").mkdir()
    for target in ("native", "wasm-wasip1"):
        (root / "wosy.toml").write_text(manifest.format(output=target))
        for body, before, dormant_paths in variants:
            (root / "src/main.w").write_text(body)
            for scope in ((), ("--main-flow-only",), ("--declared-package",)):
                for quota in ((), ("--max-errors", "2"), ("--all-errors",)):
                    completed = subprocess.run([cli, "check", *scope, *quota], cwd=root,
                                               capture_output=True, timeout=20)
                    selected = dormant_paths if quota == ("--all-errors",) else dormant_paths[:1]
                    if not quota or scope == ("--main-flow-only",):
                        selected = []
                    output = root / ".wosy/outputs/check"
                    expected = before.copy()
                    for _, files in selected:
                        expected.update(files)
                    observed = {p.name: p.read_bytes() for p in output.glob("*.json")}
                    assert (completed.returncode, completed.stdout, completed.stderr, observed) == (
                        194, b"", b"FIRST-PRUNE" + b"".join(label for label, _ in selected), expected
                    ), (target, scope, quota, completed, observed)
                    for generated in output.glob("*.json"):
                        generated.unlink()
                    count += 1
print(f"{count} exact pruned startup / dormant callable checks passed")

# The imported namespace has both startup work and a stateless declaration.
# Reaching the declaration independently must not evaluate startup work.
with tempfile.TemporaryDirectory(prefix="dev3-pruned-module-") as path:
    root = Path(path)
    src = root / "src"
    src.mkdir()
    import_decl = 'n = namespace app "aux.w";'
    stop = f'core.narrow(false, {report(194, "FIRST-PRUNE")});'
    (src / "aux.w").write_text(
        f"%%start\ncore.require(false, {report(196, 'IMPORT-ACTION')});\n{unit_dormant}\n%%end")
    count = 0
    for target in ("native", "wasm-wasip1"):
        (root / "wosy.toml").write_text(manifest.format(output=target))
        for frame, startup in (
            (import_decl, [(196, b"IMPORT-ACTION", {})]),
            (f"{import_decl}\n{stop}", [(196, b"IMPORT-ACTION", {}), (194, b"FIRST-PRUNE", {})]),
            (f"{stop}\n{import_decl}", [(194, b"FIRST-PRUNE", {})]),
        ):
            (src / "main.w").write_text(f"%%start\n{frame}\n%%end")
            for scope in ((), ("--main-flow-only",), ("--declared-package",), ("--dependencies",)):
                for quota, limit in (((), 1), (("--max-errors", "2"), 2), (("--all-errors",), None)):
                    paths = startup if scope == ("--main-flow-only",) else (
                        startup + [(195, b"DORMANT", {"leaf.json": leaf})]
                    )
                    paths = paths[:limit]
                    expected_files = {name: data for _, _, files in paths for name, data in files.items()}
                    result = subprocess.run([cli, "check", *scope, *quota], cwd=root,
                                            capture_output=True, timeout=20)
                    output = root / ".wosy/outputs/check"
                    observed = {p.name: p.read_bytes() for p in output.glob("*.json")}
                    expected = (paths[0][0], b"", b"".join(label for _, label, _ in paths), expected_files)
                    assert (result.returncode, result.stdout, result.stderr, observed) == expected, (
                        target, frame, scope, quota, result, observed, expected
                    )
                    for generated in output.glob("*.json"):
                        generated.unlink()
                    count += 1
print(f"{count} exact pruned import / dormant module checks passed")


# Qualified float helpers are authenticated by their declaration and their
# storage-free body. The initializer is neither inferred nor speculatively run.
qualified_float = float_reflection.replace(
    "    f64(f64) mirror = fn(value) { -value };", ""
).replace("mirror(left)", "n.mirror(left)")
qualified_integer = f"""
    i8(i8) dormant = fn(input) {{
        i8 answer = n.identity(input);
        core.require(answer == input, {report(196, "LOST-IDENTITY")});
        core.require(answer >= 0, {report(195, "INTEGER", "leaf.json", "answer")});
        answer
    }};
"""
qualified_boolean = f"""
    unit(i8) dormant = fn(input) {{
        if (n.negative(input)) {{
            core.require(input < 0, {report(196, "LOST-IDENTITY")});
            core.require(input < -3, {report(195, "NEGATIVE", "leaf.json", "input")});
        }};
    }};
"""
negative_witness = b'{"type":{"kind":"i8"},"value":{"kind":"range","minimum":-3,"maximum":-1}}\n'
with tempfile.TemporaryDirectory(prefix="dev3-pruned-scalar-provider-") as path:
    root = Path(path)
    src = root / "src"
    src.mkdir()
    import_decl = 'n = namespace app "aux.w";'
    stop = f'core.narrow(false, {report(194, "FIRST-PRUNE")});'
    provider = f"core.require(false, {report(196, 'IMPORT-ACTION')});"
    count = 0
    for target in ("native", "wasm-wasip1"):
        (root / "wosy.toml").write_text(manifest.format(output=target))
        for consumer, declaration, receipt in (
            (qualified_float, "f64(f64) mirror = fn(value) { -value };", (195, b"FLOAT", {})),
            (qualified_integer, "i8(i8) identity = fn(value) { value };", (195, b"INTEGER", {"leaf.json": leaf})),
            (qualified_boolean, "bool(i8) negative = fn(value) { if (value < 0) { true } else { false } };",
             (195, b"NEGATIVE", {"leaf.json": negative_witness})),
        ):
            (src / "aux.w").write_text(f"%%start\n{declaration}\n{provider}\n%%end")
            for clauses, startup in (
                ((import_decl, consumer), [(196, b"IMPORT-ACTION", {})]),
                ((import_decl, consumer, stop), [(196, b"IMPORT-ACTION", {}), (194, b"FIRST-PRUNE", {})]),
                ((stop, import_decl, consumer), [(194, b"FIRST-PRUNE", {})]),
            ):
                (src / "main.w").write_text("%%start\n" + "\n".join(clauses) + "\n%%end")
                for scope in ((), ("--main-flow-only",), ("--declared-package",), ("--dependencies",)):
                    for quota, limit in (((), 1), (("--max-errors", "2"), 2), (("--all-errors",), None)):
                        selected = (startup if scope == ("--main-flow-only",) else startup + [receipt])[:limit]
                        checked = subprocess.run([cli, "check", *scope, *quota], cwd=root,
                                                 capture_output=True, timeout=20)
                        output = root / ".wosy/outputs/check"
                        observed = {p.name: p.read_bytes() for p in output.glob("*.json")}
                        expected = {key: value for _, _, files in selected for key, value in files.items()}
                        inv = (checked.returncode, checked.stdout, checked.stderr, observed)
                        assert inv == (selected[0][0], b"", b"".join(label for _, label, _ in selected), expected), (
                            target, scope, quota, clauses, inv, selected
                        )
                        for generated in output.glob("*.json"):
                            generated.unlink()
                        count += 1
print(f"{count} exact qualified pruned scalar helper checks passed")
