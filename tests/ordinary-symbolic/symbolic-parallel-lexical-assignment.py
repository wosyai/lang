"""Independent symbolic roots preserve paths and pre-state across scalar writes."""
from pathlib import Path
import subprocess, sys, tempfile

cli=Path(sys.argv[1]).resolve()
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
def report(code,label,selection=None):
    files = '[]' if selection is None else '[{ .path = "' + selection[0] + '"; .state = '+selection[1]+'; }]'
    return '{ .stdout = ""; .stderr = "'+label+'"; .code = '+str(code)+'; .files = '+files+'; }'
def interval(minimum,maximum):
    return f'{{"type":{{"kind":"i8"}},"value":{{"kind":"range","minimum":{minimum},"maximum":{maximum}}}}}\n'.encode()
positive_partial = f"""%%start
    unit(i8) audit = fn(input) {{
        i8 current = 2;
        i8 sibling = 4;
        current, sibling = if (input > 0) {{ input }} else {{ 5 }},
                           if (input > 0) {{ current }} else {{ input }};
        if (input > 0) {{
            core.require(sibling == 2, {report(190,"DESTINATION-WRITTEN-EARLY")});
            core.require(current <= 0, {report(191,"POSITIVE",("state.json","current"))});
        }} else {{
            core.require(current == 5, {report(192,"WRONG-ARM")});
            core.require(sibling > 0, {report(193,"NEGATIVE",("branch.json","sibling"))});
        }};
    }};
%%end"""
plain = positive_partial.replace(
    """current, sibling = if (input > 0) { input } else { 5 },
                           if (input > 0) { current } else { input };""",
    "current, sibling = input, current;",
).replace("current == 5", "sibling == 2").replace("sibling > 0", "current > 0")
plain = plain.replace('.path = "branch.json"; .state = sibling', '.path = "branch.json"; .state = current')
two_paths = f"""%%start
    unit(i8) audit = fn(input) {{
        i8 selected = 2;
        i8 preceding = 4;
        selected, preceding = if (input > 0) {{ 5 }} else {{ 5 }}, selected;
        core.require(preceding == 2, {report(190,"BAD-PRESTATE")});
        core.require(selected != 5, {report(194,"BOTH")});
    }};
%%end"""
nested_paths = two_paths.replace(
    "if (input > 0) { 5 } else { 5 }",
    "if (input > 0) { if (input < 0) { 7 } else { 5 } } else { 5 }",
).replace(
    "core.require(selected != 5,",
    f"core.require(selected == 5, {report(196,'IMPOSSIBLE-ARM')});\n        core.require(selected != 5,",
)
compound_paths = two_paths.replace(
    "if (input > 0)",
    "if (input > 0 && input <= 6)",
)
nonzero_paths = two_paths.replace("input > 0", "input != 0")
boolean_values = f"""%%start
    unit(i8) audit = fn(input) {{
        bool selected = true;
        bool previous = false;
        selected, previous = if (input > 0) {{ false }} else {{ true }}, selected;
        if (!previous) {{ core.require(false, {report(197,"EARLY-BOOL")}); }};
        if (selected) {{
            core.require(input > 0, {report(196,"NEGATIVE",("branch.json","input"))});
        }} else {{
            core.require(input <= 0, {report(197,"POSITIVE",("state.json","input"))});
        }};
    }};
%%end"""
effectful_symbolic = f"""%%start
    unit(i8) audit = fn(input) {{
        i8 current = 2;
        i8 sibling = 4;
        current, sibling = if (input > 0) {{
            core.narrow(input > 2, {report(190,"WRONG-NARROW")});
            core.require(input < 4, {report(191,"ARM",("arm.json","input"))});
            input
        }} else {{ 5 }}, if (input > 0) {{ current }} else {{ input }};
        if (input > 0) {{
            core.require(sibling == 2, {report(192,"BAD-PRESTATE")});
            core.require(current > 2, {report(193,"LOST-NARROW")});
        }} else {{
            core.require(current == 5, {report(194,"WRONG-ARM")});
            core.require(sibling > 0, {report(195,"NEGATIVE",("branch.json","sibling"))});
        }};
    }};
%%end"""
arm_scoped_coordinates = effectful_symbolic.replace(
    "core.narrow(input > 2,", "i8 captured = input;\n            core.narrow(captured > 2,",
).replace(
    "core.require(input < 4,", "core.require(captured < 4,",
).replace(".state = input;", ".state = captured;").replace(
    "            input\n        } else { 5 }", "            captured\n        } else { i8 local = 5; local }",
)
pruned_both = f"""%%start
    unit(i8) audit = fn(input) {{
        i8 current = 2;
        i8 sibling = 4;
        current, sibling = if (input > 0) {{
            core.narrow(input <= 0, {report(198,"THEN-PRUNED")});
            5
        }} else {{
            core.narrow(input > 0, {report(199,"ELSE-PRUNED")});
            6
        }}, current;
        core.require(sibling == 0, {report(200,"UNREACHABLE-ASSIGNMENT-CONTINUATION")});
    }};
%%end"""
affine_transfer = f"""%%start
    unit(i8) audit = fn(input) {{
        core.narrow(input >= 0 && input <= 4, {report(190,"NO-VALID-ENTRY")});
        i8 first = input;
        i8 second = input + 1;
        first, second = second, first;
        if (first == 3) {{ core.require(second != 2, {report(196,"HIGH",("branch.json","second"))}); }};
    }};
%%end"""
affine_reflect = f"""%%start
    unit(i8) audit = fn(input) {{
        core.narrow(input >= 0 && input <= 4, {report(190,"NO-VALID-ENTRY")});
        i8 left = input;
        i8 right = 10 - input;
        i8 last = 0;
        left, right, last = right, left, right;
        core.require(left == last, {report(195,"DUPLICATED-ORIGIN-LOST")});
        if (left == 7) {{ core.require(right != 3, {report(196,"REFLECTED",("branch.json","right"))}); }};
    }};
%%end"""
affine_forget = f"""%%start
    unit(i8) audit = fn(input) {{
        core.narrow(input >= 0 && input <= 4, {report(190,"NO-VALID-ENTRY")});
        i8 offset = input + 1;
        i8 prev = 0;
        offset, prev = 6, offset;
        core.require(offset == 6, {report(195,"STALE-CORRELATION")});
        if (input == 2) {{ core.require(prev != 3, {report(196,"FAITHFUL",("branch.json","prev"))}); }};
    }};
%%end"""
affine_arithmetic_rhs = f"""%%start
    unit(i8) audit = fn(input) {{
        core.narrow(input >= 0 && input <= 4, {report(190,"NO-VALID-ENTRY")});
        i8 first = input;
        i8 second = 0;
        first, second = first + 1, first;
        if (first == 3) {{ core.require(second != 2, {report(196,"PRESTATE",("branch.json","second"))}); }};
    }};
%%end"""
arm_local_write = f"""%%start
    unit(i8) audit = fn(input) {{
        i8 selected = 2;
        i8 previous = 4;
        selected, previous = if (input > 0) {{
            i8 local = input;
            core.require(local <= 127, {report(190,"BAD-BINDING")});
            local = 9;
            local
        }} else {{ 5 }}, selected;
        core.require(previous == 2, {report(191,"BAD-PRESTATE")});
        if (input > 0) {{
            core.require(selected != 9, {report(196,"LOCAL-WRITE",("branch.json","selected"))});
        }};
    }};
%%end"""
arm_affine_return = f"""%%start
    unit(i8) audit = fn(input) {{
        core.narrow(input >= 0 && input <= 4, {report(190,"NO-VALID-ENTRY")});
        i8 selected = 2;
        i8 previous = 4;
        selected, previous = if (input > 0) {{
            i8 local = input + 1;
            local
        }} else {{ 5 }}, input;
        if (selected == 3) {{
            core.require(previous != 2, {report(196,"AFFINE-ARM",("branch.json","previous"))});
        }};
    }};
%%end"""
arm_local_copy_write = f"""%%start
    unit(i8) audit = fn(input) {{
        i8 selected = 2;
        i8 previous = 4;
        selected, previous = if (input > 0) {{
            i8 local = 6;
            core.require(local == 6, {report(190,"BAD-BINDING")});
            local = input;
            local
        }} else {{ 5 }}, selected;
        core.require(previous == 2, {report(191,"BAD-PRESTATE")});
        if (input > 0) {{
            core.require(selected > 0, {report(195,"LOST-POSITIVE")});
            core.require(selected <= 3, {report(196,"LOCAL-COPY",("branch.json","selected"))});
        }};
    }};
%%end"""
outward_value_arm_write = f"""%%start
    unit(i8) audit = fn(input) {{
        i8 first = 2;
        i8 second = 4;
        first, second = if (input > 0) {{
            first = 7;
            first
        }} else {{ 5 }}, first;
        if (input > 0) {{
            core.require(first == 7, {report(195,"BAD-FIRST")});
            core.require(second != 7, {report(196,"RHS-SIDE-EFFECT",("branch.json","second"))});
        }} else {{
            core.require(second == 2, {report(197,"SIDE-EFFECT-ESCAPED-ELSE")});
        }};
    }};
%%end"""
prior_singleton_before_clobber = outward_value_arm_write.replace(
    "first, second = if (input > 0) {\n            first = 7;\n            first\n        } else { 5 }, first;",
    "first, second = first, if (input > 0) {\n            first = 7;\n            first\n        } else { 5 };"
).replace("first == 7", "first == 2").replace("second == 2", "second == 5")
prior_alias_before_clobber = f"""%%start
    unit(i8) audit = fn(input) {{
        i8 first = input;
        i8 second = 4;
        first, second = first, if (input > 0) {{
            first = 7;
            first
        }} else {{ 5 }};
        if (input > 0) {{
            core.require(second == 7, {report(195,"BAD-LATER-RHS")});
            core.require(first <= 3, {report(196,"CAPTURED-ALIAS",("branch.json","first"))});
        }} else {{
            core.require(second == 5, {report(197,"BAD-ELSE")});
        }};
    }};
%%end"""
ordinary_call_rhs = f"""%%start
    i8(i8) forward = fn(argument) {{ argument }};
    unit(i8) audit = fn(input) {{
        i8 first = 2;
        i8 second = 4;
        i8 forwarded = forward(input);
        first, second = forwarded, first;
        core.require(second == 2, {report(195,"LOST-PRESTATE")});
        core.require(first <= 0, {report(196,"CALL-RHS",("branch.json","first"))});
    }};
%%end"""
affine_bound_call = f"""%%start
    i8(i8) advance = fn(argument) {{ argument + 1 }};
    unit(i8) audit = fn(input) {{
        core.narrow(input >= 0 && input <= 4, {report(190,"NO-ENTRY")});
        i8 first = 2;
        i8 second = 4;
        i8 forwarded = advance(input);
        first, second = forwarded, input;
        if (first == 3) {{
            core.require(second != 2, {report(196,"AFFINE-CALL",("branch.json","second"))});
        }};
    }};
%%end"""
narrow_direct_call = ordinary_call_rhs.replace(
    "fn(argument) { argument }",
    f"fn(argument) {{ core.narrow(argument >= 0, {report(194,'CALL-NARROW',('callee.json','argument'))}); argument }}",
).replace(
    "i8 forwarded = forward(input);\n        first, second = forwarded, first;",
    "first, second = forward(input), first;",
)
two_direct_calls = affine_bound_call.replace(
    "i8 forwarded = advance(input);\n        first, second = forwarded, input;",
    "first, second = advance(input), advance(input);",
).replace("second != 2", "second != 3")
multi_pruned = f"""%%start
    i8(i8) reject = fn(input) {{
        core.narrow(input >= 0, {report(194,"FIRST-PRUNE",("first.json","input"))});
        input
    }};
    i8(i8) later = fn(input) {{
        core.narrow(input < 0, {report(195,"LATER-CALL",("later.json","input"))});
        input
    }};
    unit(i8) audit = fn(input) {{
        i8 sample = 2;
        i8 next = 3;
        sample, next = reject(input), later(sample);
        core.require(next > sample, {report(196,"OUTER")});
    }};
    audit(-3);
%%end"""
second_narrow = f"""%%start
    i8(i8) forward = fn(input) {{ input }};
    i8(i8) nonnegative = fn(input) {{
        core.narrow(input >= 0, {report(195,"SECOND-NARROW",("later.json","input"))});
        input
    }};
    unit(i8) audit = fn(input) {{
        i8 first = 2;
        i8 second = 4;
        core.require(first == 2 && second == 4, {report(197,"BEFORE")});
        first, second = forward(input), nonnegative(input);
        core.require(first > 0, {report(196,"PRUNED-FIRST",("first.json","first"))});
        core.require(second >= 0, {report(198,"SECOND")});
    }};
%%end"""
cases = (
    ("reached-multi-call-first-empty-prevents-later", multi_pruned, 194, b"FIRST-PRUNE", b"",
        {"first.json": b'{"type":{"kind":"i8"},"value":-3}\n'}, {}),

    ("reached-direct-call-in-simultaneous-rhs", ordinary_call_rhs.replace(
        "i8 forwarded = forward(input);\n        first, second = forwarded, first;",
        "first, second = forward(input), first;").replace("%%end", "audit(1);\n%%end"),
        196, b"CALL-RHS", b"", {"branch.json": b'{"type":{"kind":"i8"},"value":1}\n'}, {}),
    ("direct-symbolic-call-in-simultaneous-rhs", ordinary_call_rhs.replace(
        "i8 forwarded = forward(input);\n        first, second = forwarded, first;",
        "first, second = forward(input), first;"),
        196, b"CALL-RHS", b"", {"branch.json": interval(1,127)}, {}),
    ("symbolic-call-in-second-rhs-keeps-first-sample", ordinary_call_rhs.replace(
        "i8 forwarded = forward(input);\n        first, second = forwarded, first;",
        "first, second = second, forward(input);",
    ).replace("second == 2", "first == 4").replace("first <= 0", "second <= 0")
        .replace(".state = first", ".state = second"),
        196, b"CALL-RHS", b"", {"branch.json": interval(1,127)}, {}),
    ("direct-call-narrow-prunes-only-part-of-the-set", narrow_direct_call,
        196, b"CALL-RHS", b"", {"branch.json": interval(1,127)}, {}),
    ("reached-direct-call-narrow-prunes-whole-set",
        narrow_direct_call.replace("%%end", "audit(-1);\n%%end"),
        194, b"CALL-NARROW", b"", {"callee.json": b'{"type":{"kind":"i8"},"value":-1}\n'}, {}),
    ("two-direct-affine-calls-share-the-original-input", two_direct_calls,
        196, b"AFFINE-CALL", b"", {"branch.json": b'{"type":{"kind":"i8"},"value":3}\n'}, {}),
    ("reached-direct-call-pair-shares-the-original-input",
        two_direct_calls.replace("%%end", "audit(2);\n%%end"),
        196, b"AFFINE-CALL", b"", {"branch.json": b'{"type":{"kind":"i8"},"value":3}\n'}, {}),
    ("second-call-prunes-earlier-correlated-sample", second_narrow,
        196, b"PRUNED-FIRST", b"", {"first.json": b'{"type":{"kind":"i8"},"value":0}\n'}, {}),
    ("direct-affine-call-in-simultaneous-rhs", affine_bound_call.replace(
        "i8 forwarded = advance(input);\n        first, second = forwarded, input;",
        "first, second = advance(input), input;"),
        196, b"AFFINE-CALL", b"", {"branch.json": b'{"type":{"kind":"i8"},"value":2}\n'}, {}),
    ("affine-bound-call-followed-by-simultaneous-transfer", affine_bound_call,
        196, b"AFFINE-CALL", b"", {"branch.json": b'{"type":{"kind":"i8"},"value":2}\n'}, {}),
    ("bound-symbolic-call-followed-by-simultaneous-transfer", ordinary_call_rhs,
        196, b"CALL-RHS", b"", {"branch.json": interval(1,127)}, {}),
    ("captured-singleton-before-outer-clobber", prior_singleton_before_clobber,
        196, b"RHS-SIDE-EFFECT", b"", {"branch.json": b'{"type":{"kind":"i8"},"value":7}\n'}, {}),
    ("captured-alias-before-outer-clobber", prior_alias_before_clobber,
        196, b"CAPTURED-ALIAS", b"", {"branch.json": interval(4,127)}, {}),
    ("captured-literal-precedes-outward-write", outward_value_arm_write.replace(
        "first, second = if (input > 0) {\n            first = 7;\n            first\n        } else { 5 }, first;",
        "first, second = 9, if (input > 0) {\n            first = 7;\n            first\n        } else { 5 };")
        .replace("first == 7","first == 9").replace("second == 2","second == 5"),
        196, b"RHS-SIDE-EFFECT", b"",
        {"branch.json": b'{"type":{"kind":"i8"},"value":7}\n'}, {}),
    ("outer-write-before-any-capture-observed-by-later-rhs", outward_value_arm_write, 196, b"RHS-SIDE-EFFECT", b"",
        {"branch.json": b'{"type":{"kind":"i8"},"value":7}\n'}, {}),
    ("private-symbolic-copy-written-in-value-arm", arm_local_copy_write, 196, b"LOCAL-COPY", b"",
        {"branch.json": interval(4,127)}, {}),
    ("affine-reflected-origin", affine_reflect, 196, b"REFLECTED", b"",
        {"branch.json": b'{"type":{"kind":"i8"},"value":3}\n'}, {}),
    ("affine-overwrite-retains-sibling", affine_forget, 196, b"FAITHFUL", b"",
        {"branch.json": b'{"type":{"kind":"i8"},"value":3}\n'}, {}),
    ("affine-local-returned-from-value-arm", arm_affine_return, 196, b"AFFINE-ARM", b"",
        {"branch.json": b'{"type":{"kind":"i8"},"value":2}\n'}, {}),
    ("private-literal-written-in-value-arm", arm_local_write.replace(
        "i8 local = input;\n            core.require(local <= 127", "i8 local = 6;\n            core.require(local == 6"),
        196, b"LOCAL-WRITE", b"", {"branch.json": b'{"type":{"kind":"i8"},"value":9}\n'}, {}),
    ("private-scalar-written-in-value-arm", arm_local_write, 196, b"LOCAL-WRITE", b"",
        {"branch.json": b'{"type":{"kind":"i8"},"value":9}\n'}, {}),
    ("affine-arithmetic-rhs", affine_arithmetic_rhs, 196, b"PRESTATE", b"",
        {"branch.json": b'{"type":{"kind":"i8"},"value":2}\n'}, {}),
    ("affine-coordinate-swap", affine_transfer, 196, b"HIGH", b"",
        {"branch.json": b'{"type":{"kind":"i8"},"value":2}\n'}, {}),
    ("plain-symbolic-writes", plain, 191, b"POSITIVE", b"NEGATIVE",
        {"state.json": interval(1,127)}, {"branch.json": interval(-128,0)}),
    ("correlated-symbolic-writes", positive_partial, 191, b"POSITIVE", b"NEGATIVE",
        {"state.json": interval(1,127)}, {"branch.json": interval(-128,0)}),
    ("equal-values-retain-structural-branches", two_paths, 194, b"BOTH", b"BOTH", {}, {}),
    ("nested-conditional-keeps-only-real-branches", nested_paths, 194, b"BOTH", b"BOTH", {}, {}),
    ("short-circuit-retains-three-histories", compound_paths, 194, b"BOTH", b"BOTH", {}, {}),
    ("disjoint-values-share-one-structural-path", nonzero_paths, 194, b"BOTH", b"BOTH", {}, {}),
    ("simultaneous-booleans-keep-old-destination", boolean_values, 196, b"NEGATIVE", b"POSITIVE",
        {"branch.json": interval(-128,0)}, {"state.json": interval(1,127)}),
    ("direct-symbolic-comparison", boolean_values.replace(
        "if (input > 0) { false } else { true }", "input <= 0"),
        196, b"NEGATIVE", b"POSITIVE",
        {"branch.json": interval(-128,0)}, {"state.json": interval(1,127)}),
    ("grouped-symbolic-comparison", boolean_values.replace(
        "if (input > 0) { false } else { true }", "(input <= 0) && (input >= -128)"),
        196, b"NEGATIVE", b"POSITIVE",
        {"branch.json": interval(-128,0)}, {"state.json": interval(1,127)}),
    ("symbolic-directives-in-value-arm", effectful_symbolic, 191, b"ARM", b"NEGATIVE",
        {"arm.json": interval(4,127)}, {"branch.json": interval(-128,0)}),
    ("symbolic-arm-lexicals-project-to-parent", arm_scoped_coordinates, 191, b"ARM", b"NEGATIVE",
        {"arm.json": interval(4,127)}, {"branch.json": interval(-128,0)}),
    ("narrow-prunes-both-value-arms", pruned_both, 198, b"THEN-PRUNED", b"ELSE-PRUNED", {}, {}),
)

count=0
with tempfile.TemporaryDirectory(prefix="dev3-projected-narrow-") as path:
    root=Path(path)
    (root/"src").mkdir()
    for target in ("native","wasm-wasip1"):
        (root/"wosy.toml").write_text(manifest.format(output=target))
        for name,text,code,stderr,later,files,other in cases:
            (root/"src/main.w").write_text(text)
            scopes = (("--main-flow-only",),) if name.startswith("reached-multi-call-") else (
                (), ("--main-flow-only",), ("--declared-package",),
            )
            for scope in scopes:
                for quota in ((),("--max-errors","2"),("--all-errors",)):
                    run=subprocess.run([cli,"check",*scope,*quota],cwd=root,capture_output=True,timeout=20)
                    output=root/".wosy/outputs/check"
                    observed={p.name:p.read_bytes() for p in output.glob("*.json")}
                    print(target,name,scope,quota,run.returncode,run.stderr,observed,flush=True)
                    if scope == ("--main-flow-only",) and not name.startswith(("reached-direct-call-", "reached-multi-call-")):
                        assert (run.returncode,run.stdout,run.stderr,observed) == (0,b"",b"",{}),run
                    else:
                        expected = stderr + (later if quota else b"")
                        if name == "short-circuit-retains-three-histories" and quota == ("--all-errors",):
                            expected += later
                        assert (run.returncode,run.stdout,run.stderr) == (code,b"",expected),run
                        assert observed == (files|other if quota else files),observed
                    for p in output.glob("*.json"): p.unlink()
                    count+=1
print(f"{count} symbolic parallel lexical assignment checks passed")
