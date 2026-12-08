"""An exact startup value can choose one written arm without checking an unreached arm."""
from pathlib import Path
import subprocess, sys, tempfile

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
def report(code, label, files='[]'):
    return '{ .stdout = ""; .stderr = "'+label+'"; .code = '+str(code)+'; .files = '+files+'; }'

conditional = f"""%%start
    i8(i8) revise = fn(entry) {{
        i8 current = 2;
        i8 previous = current;
        core.require(previous != 2, {report(196,"PRIOR")});
        current = if (entry > 0) {{ entry }} else {{
            core.require(false, {report(197,"ARM-EFFECT")});
            4
        }};
        core.require(previous != 2, {report(198,"UNCHANGED-OLD",'[{.path = "state.json"; .state = previous;}]')});
        current
    }};
    i8 saved = revise(7);
    core.require(saved != 7, {report(199,"RETURNED-SELECTED")});
%%end"""
boolean = f"""%%start
    i8(i8) revise = fn(entry) {{
        bool choosing = false;
        bool flag = true;
        flag = if (choosing) {{ true }} else {{ false }};
        if (flag) {{ 9 }} else {{ entry }}
    }};
    i8 saved = revise(7);
    core.require(saved != 7, {report(199,"RETURNED-ELSE")});
%%end"""
invalid = conditional.replace('revise(7)','revise(0)').replace('previous != 2','previous == 2')
no_failed_require = conditional.replace('previous != 2','previous == 2').replace('saved != 7','saved == 7')
nested = f"""%%start
    i8(i8) revise = fn(entry) {{
        i8 current = 2;
        i8 previous = current;
        current = entry;
        core.require(previous != 2, {report(188,"REVISED", '[{.path = "previous.json"; .state = previous;}, {.path = "current.json"; .state = current;}]')});
        current
    }};
    i8(i8) forward = fn(entry) {{
        i8 received = revise(entry);
        received
    }};
    i8 saved = forward(7);
    core.require(saved != 7, {report(189,"AFTER-WRITE")});
%%end"""
tail_forward = nested.replace("i8 received = revise(entry);\n        received", "revise(entry)")
nested_files = {
    "previous.json": b'{"type":{"kind":"i8"},"value":2}\n',
    "current.json": b'{"type":{"kind":"i8"},"value":7}\n',
}

# Two structural call sites may report the very same source requirement.
# Do not request the same output filename twice: that is a separate publication
# conflict, not the ordering or identity property under test here.
sequential = nested.replace(
    '[{.path = "previous.json"; .state = previous;}, {.path = "current.json"; .state = current;}]', '[]'
).replace(
    "i8 received = revise(entry);\n        received",
    "i8 received = revise(entry);\n        i8 next = revise(received);\n        next",
)

sequential_computed = sequential.replace("current\n    }", "current + 1\n    }").replace("saved != 7", "saved != 9")

# The RHS reads the old destination; the captured old local remains at 2.
computed_write = nested.replace("current = entry;", "current = current + entry;").replace("saved != 7", "saved != 9")
computed_write_files = dict(nested_files, **{
    "current.json": b'{"type":{"kind":"i8"},"value":9}\n',
})
reversed_write = computed_write.replace("current + entry", "current - entry").replace("saved != 9", "saved != -5")
reversed_write_files = dict(nested_files, **{
    "current.json": b'{"type":{"kind":"i8"},"value":-5}\n',
})
# Both lanes yield 9 from different operations. Evaluating the siblings on
# the wrong concrete tuple instead would yield -5.
conditional_computed_write = computed_write.replace(
    "current + entry", "if (entry > 0) { current + entry } else { current - entry }",
)
conditional_negative_write = conditional_computed_write.replace("forward(7)", "forward(-7)")
computed_boolean_write = boolean.replace("bool choosing = false;\n        ", "").replace(
    "flag = if (choosing) { true } else { false };", "flag = entry < 0;",
).replace("RETURNED-ELSE", "AFTER-COMPARISON")
computed_boolean_negative_write = computed_boolean_write.replace("revise(7)", "revise(-7)").replace("saved != 7", "saved != 9")
nested_operation_write = computed_write.replace("current + entry", "(current + entry) * 2").replace("saved != 9", "saved != 18")
nested_operation_files = dict(nested_files, **{
    "current.json": b'{"type":{"kind":"i8"},"value":18}\n',
})
nested_operation_return = nested.replace("current\n    }", "(current + 1) * 2\n    }").replace("saved != 7", "saved != 16")
parallel_exact_write = nested.replace(
    "current = entry;", "i8 produced = entry;\n        current, produced = produced, current + entry;",
).replace("current\n    }", "produced\n    }").replace("saved != 7", "saved != 9")

# An implementation may not pick a fixed small number of supported slots.
slots = [f"slot{index}" for index in range(32)]
wide_binding = " ".join(f"i8 {slot} = {index if index else 'entry'};" for index, slot in enumerate(slots))
wide_left = ", ".join(slots)
wide_right = ", ".join(slots[1:] + [slots[0] + " + 1"])
wide_values = [*range(1, len(slots)), 8]
wide_reports = " ".join(
    f"core.require({slot} != {value}, {report(188, f'SLOT{index};')});"
    for index, (slot, value) in enumerate(zip(slots, wide_values))
)
wide_output = "".join(f"SLOT{index};" for index in range(len(slots))).encode() + b"AFTER-WIDE"
wide_parallel_write = f"""%%start
    i8(i8) rotate = fn(entry) {{
        {wide_binding}
        {wide_left} = {wide_right};
        {wide_reports}
        {slots[-1]}
    }};
    i8 saved = rotate(7);
    core.require(saved != 8, {report(189,"AFTER-WIDE")});
%%end"""
branch_effect_order = conditional.replace("revise(7)", "revise(0)")
branch_narrow = invalid.replace("core.require(false,", "core.narrow(false,")
nested_branch_effect = f"""%%start
    i8(i8) revise = fn(entry) {{
        i8 current = 2;
        i8 prior = current;
        current = if (entry > 0) {{
            i8 adjusted = entry;
            if (adjusted > 2) {{
                core.require(false, {report(186, "INNER", '[{.path = "branch.json"; .state = adjusted;}]')});
                adjusted + 1
            }} else {{ adjusted }}
        }} else {{ entry }};
        core.require(prior != 2, {report(187, "AFTER-BRANCH", '[{.path = "result.json"; .state = current;}]')});
        current
    }};
    i8 saved = revise(7);
    core.require(saved != 8, {report(189, "RETURNED-BRANCH")});
%%end"""
branch_file = {"branch.json": b'{"type":{"kind":"i8"},"value":7}\n'}
after_branch_files = dict(branch_file, **{"result.json": b'{"type":{"kind":"i8"},"value":8}\n'})
parallel_arm_effects = f"""%%start
    i8(i8) revise = fn(entry) {{
        i8 current = 2;
        i8 previous = 3;
        i8 final_value = 4;
        current, previous, final_value = if (entry > 0) {{
            core.require(false, {report(181,"ARM-FIRST")});
            entry
        }} else {{
            previous
        }}, current, if (previous == 3) {{
            core.require(false, {report(182,"ARM-SECOND")});
            current + previous
        }} else {{
            final_value
        }};
        core.require(current != 7, {report(183,"FIRST-DEST")});
        core.require(previous != 2, {report(184,"SECOND-DEST")});
        core.require(final_value != 5, {report(185,"THIRD-DEST")});
        final_value
    }};
    i8 saved = revise(7);
    core.require(saved != 5, {report(190,"AFTER-PARALLEL")});
%%end"""
parallel_arm_narrow = parallel_arm_effects.replace("core.require(false,", "core.narrow(false,", 1)
parallel_call_assignment = r'''%%start
    i8(i8) source_value = fn(entry) {
        core.require(entry != 7, { .stdout = ""; .stderr = "CALL"; .code = 181; .files = []; });
        entry
    };
    i8(i8) revise = fn(entry) {
        i8 current = 2;
        i8 previous = 3;
        current, previous = source_value(entry), current;
        core.require(current != 7, { .stdout = ""; .stderr = "NEW"; .code = 182; .files = []; });
        core.require(previous != 2, { .stdout = ""; .stderr = "PRIOR"; .code = 183; .files = []; });
        current
    };
    i8 observed = revise(7);
    core.require(observed != 7, { .stdout = ""; .stderr = "RETURN"; .code = 184; .files = []; });
%%end
'''
parallel_call_assignment_pruned = parallel_call_assignment.replace("core.require(entry != 7", "core.narrow(entry != 7")
parallel_call_assignment_ordered = parallel_call_assignment.replace(
    "current, previous = source_value(entry), current;",
    "current, previous = source_value(entry), source_value(current);",
).replace('entry != 7, { .stdout = ""; .stderr = "CALL"', 'false, { .stdout = ""; .stderr = "CALL"')
parameter_write = nested.replace("i8 current = 2;", "i8 current = entry;").replace(
    "        current = entry;", "        entry = entry + 2; core.require(current == 7, "+report(190,"PRIOR-CHANGED")+");",
).replace("previous != 2","previous != 7").replace(".state = current;",".state = entry;").replace(
    "        current\n", "        entry\n",
).replace("saved != 7","saved != 9")
parameter_parallel = parameter_write.replace("entry = entry + 2;", "current, entry = entry + 2, current + 3;").replace(
    "current == 7","current == 9",
).replace("saved != 9","saved != 10")
parameter_files = {
    "previous.json": b'{"type":{"kind":"i8"},"value":7}\n',
    "current.json": b'{"type":{"kind":"i8"},"value":9}\n',
}
parameter_parallel_files = dict(parameter_files, **{
    "current.json": b'{"type":{"kind":"i8"},"value":10}\n',
})
cases = (
    ("by-value-formal-write-retains-previous", parameter_write,
        (188,b"REVISED",parameter_files),(188,b"REVISEDAFTER-WRITE",parameter_files)),
    ("parallel-formal-write-reads-both-old-values", parameter_parallel,
        (188,b"REVISED",parameter_parallel_files),(188,b"REVISEDAFTER-WRITE",parameter_parallel_files)),
    ("ordered-direct-returns-not-replayed", parallel_call_assignment_ordered, (181,b"CALL",{}), (181,b"CALLCALLNEWPRIORRETURN",{})),
    ("pruned-direct-return-skips-group", parallel_call_assignment_pruned, (181,b"CALL",{}), (181,b"CALL",{})),
    ("parallel-call-assignment", parallel_call_assignment, (181,b"CALL",{}), (181,b"CALLNEWPRIORRETURN",{})),
    ("ordered-parallel-arms", parallel_arm_effects, (181,b"ARM-FIRST",{}),
        (181,b"ARM-FIRSTARM-SECONDFIRST-DESTSECOND-DESTTHIRD-DESTAFTER-PARALLEL",{})),
    ("narrow-stops-parallel-arms", parallel_arm_narrow, (181,b"ARM-FIRST",{}), (181,b"ARM-FIRST",{})),
    ("narrow-in-reached-arm", branch_narrow, (197,b"ARM-EFFECT",{}), (197,b"ARM-EFFECT",{})),
    ("nested-reached-arm-effect", nested_branch_effect, (186,b"INNER",branch_file),
        (186,b"INNERAFTER-BRANCHRETURNED-BRANCH",after_branch_files)),
    ("authored-order-around-arm", branch_effect_order,
        (196,b"PRIOR",{}), (196,b"PRIORARM-EFFECTUNCHANGED-OLD",
            {"state.json":b'{"type":{"kind":"i8"},"value":2}\n'})),
    ("wide-parallel-exact-prestate", wide_parallel_write,
        (188, b"SLOT0;", {}), (188, wide_output, {})),
    ("parallel-exact-prestate", parallel_exact_write,
        (188, b"REVISED", nested_files), (188, b"REVISEDAFTER-WRITE", nested_files)),
    ("unreached-effect", conditional,
        (196, b"PRIOR", {}), (196, b"PRIORUNCHANGED-OLDRETURNED-SELECTED",
            {"state.json":b'{"type":{"kind":"i8"},"value":2}\n'})),
    ("reached-authored-effect", invalid, (197,b"ARM-EFFECT",{}), (197,b"ARM-EFFECT",{})),
    ("tail-local-write", tail_forward,
        (188, b"REVISED", nested_files), (188, b"REVISEDAFTER-WRITE", nested_files)),
    ("sequential-local-continuations", sequential,
        (188, b"REVISED", {}), (188, b"REVISEDREVISEDAFTER-WRITE", {})),
    ("sequential-computed-returns", sequential_computed,
        (188, b"REVISED", {}), (188, b"REVISEDREVISEDAFTER-WRITE", {})),
    ("reversed-lexical-write", reversed_write,
        (188, b"REVISED", reversed_write_files), (188, b"REVISEDAFTER-WRITE", reversed_write_files)),
    ("computed-branch-positive", conditional_computed_write,
        (188, b"REVISED", computed_write_files), (188, b"REVISEDAFTER-WRITE", computed_write_files)),
    ("computed-branch-negative", conditional_negative_write,
        (188, b"REVISED", computed_write_files), (188, b"REVISEDAFTER-WRITE", computed_write_files)),
    ("computed-lexical-write", computed_write,
        (188, b"REVISED", computed_write_files), (188, b"REVISEDAFTER-WRITE", computed_write_files)),
    ("nested-operation-before-write", nested_operation_write,
        (188, b"REVISED", nested_operation_files), (188, b"REVISEDAFTER-WRITE", nested_operation_files)),
    ("nested-operation-after-write", nested_operation_return,
        (188, b"REVISED", nested_files), (188, b"REVISEDAFTER-WRITE", nested_files)),
    ("nested-local-write", nested,
        (188, b"REVISED", nested_files), (188, b"REVISEDAFTER-WRITE", nested_files)),
    ("computed-boolean-positive", computed_boolean_write, (199,b"AFTER-COMPARISON",{}), (199,b"AFTER-COMPARISON",{})),
    ("computed-boolean-negative", computed_boolean_negative_write, (199,b"AFTER-COMPARISON",{}), (199,b"AFTER-COMPARISON",{})),
    ("boolean-chooses-return", boolean, (199,b"RETURNED-ELSE",{}), (199,b"RETURNED-ELSE",{})),
    ("proves-lexical-alias-and-return", no_failed_require, (0,b"",{}), (0,b"",{})),
)
count = 0
with tempfile.TemporaryDirectory(prefix="dev3-exact-return-write-") as path:
    root = Path(path)
    (root/'src').mkdir()
    for target in ("native", "wasm-wasip1"):
        (root/'wosy.toml').write_text(manifest.format(output=target))
        for name, text, first, all_errors in cases:
            (root/'src/main.w').write_text(text)
            for scope in ((),("--main-flow-only",),("--declared-package",)):
                for quota, expected in (((),first),(("--all-errors",),all_errors)):
                    actual = subprocess.run([cli,"check",*scope,*quota], cwd=root, capture_output=True,timeout=20)
                    out = root/".wosy/outputs/check"
                    artifacts = {p.name:p.read_bytes() for p in out.glob("*.json")}
                    code, stderr, files = expected
                    print(target,name,scope,quota,actual.returncode,actual.stderr,artifacts,flush=True)
                    assert actual.returncode == code and not actual.stdout, actual
                    if stderr is None:
                        assert b"unsupported analysis" in actual.stderr and b"ARM-EFFECT" not in actual.stderr, actual
                    else:
                        assert actual.stderr == stderr, actual
                    assert artifacts == files, (artifacts,files)
                    for p in out.glob("*.json"): p.unlink()
                    count += 1
print(f"{count} exact scalar startup write checks passed")
