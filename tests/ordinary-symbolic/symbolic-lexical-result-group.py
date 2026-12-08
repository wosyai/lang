"""Expose joint output aliases of a direct typed call in a symbolic lexical scope."""
from itertools import product
from pathlib import Path
import subprocess
import sys
import tempfile

cli = Path(sys.argv[1]).resolve(strict=True)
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

def report(code, label, expression=None):
    files = "[]" if expression is None else f'[{{ .path = "sample.json"; .state = {expression}; }}]'
    return f'{{ .stdout = ""; .stderr = "{label}"; .code = {code}; .files = {files}; }}'

cases = (
    ("(i8, i8)(i8) pair = fn(value) { value, value };", "pair(input)",
     "first == second", "first <= 0", "second"),
    ("(i8, i8)(i8, i8) pair = fn(value, preset) { preset, value };", "pair(input, 7)",
     "first == 7", "second <= 0", "second"),
    ("(i8, i8, i8)(i8) pair = fn(value) { value, 9, value };", "pair(input)",
     "first == third && second == 9", "first <= 0", "third"),
    ("(i8, i8)(i8) pair = fn(value) { if (value > 0) { value, 1 } else { 0, value } };",
     "pair(input)", "second <= first",
     "first <= 0", "first"),
    ("""(i8, i8)(i8) pair = fn(value) {
    if (value > 0) {
        if (value > 1) { value, 1 } else { 0, 0 }
    } else { 0, value }
};""", "pair(input)", "second <= first",
     "first <= 0", "first"),
    ("""(i8, i8)(i8) pair = fn(value) {
    if (value > 0) {
        if (value < 100) { value + 1, value } else { 0, 0 }
    } else { 0, 0 }
};""", "pair(input)", "second <= first",
     "first <= 0", "first"),
)
count = 0
with tempfile.TemporaryDirectory(prefix="dev3-lexical-result-group-") as directory:
    root = Path(directory)
    (root / "src").mkdir()
    for target in ("native", "wasm-wasip1"):
        (root / "wosy.toml").write_text(manifest.format(output=target), encoding="utf-8")
        for provider, call, invariant, tested, witness in cases:
            receivers = "i8 first, i8 second, i8 third" if witness == "third" else "i8 first, i8 second"
            source = f"""%%start
{provider}
unit(i8) audit = fn(input) {{
    {receivers} = {call};
    core.require({invariant}, {report(194, "LOST-GROUP")});
    core.require({tested}, {report(195, "GROUP", witness)});
}};
%%end"""
            sources = [source]
            if receivers == "i8 first, i8 second":
                # The first write would change `first` before the second
                # returned slot if the call read a mutable destination after
                # publishing its outputs. It must see the entire old frame.
                via_assignment = source.replace(f"{receivers} = {call};", f"""
    i8 first = input;
    i8 second = 0;
    first, second = {call.replace('input', 'first')};
""")
                sources.append(via_assignment)
            if witness != "third" and "preset" not in provider:
                # Ordered projection must keep slot zero even though the
                # second slot exists and may differ in the chosen arm.
                prefix = source.replace(receivers, "i8 first")
                prefix = prefix.replace(invariant, "first == first").replace(
                    report(195, "GROUP", witness), report(195, "GROUP", "first"))
                sources.append(prefix)
                sources.append(prefix.replace(f"i8 first = {call};",
                    f"i8 first = input; first = {call.replace('input', 'first')};"))
            for flow, reached, qualified in product(sources, (None, 3, 0), (False, True)):
                if qualified:
                    (root / "src/groups.w").write_text(f"%%start\n{provider}\n%%end", encoding="utf-8")
                    flow = flow.replace(provider, 'provider = namespace app "groups.w";').replace(
                        " = pair(", " = provider.pair(")
                else:
                    (root / "src/groups.w").unlink(missing_ok=True)
                checked_source = flow if reached is None else flow.replace("%%end", f"audit({reached});\n%%end")
                (root / "src/main.w").write_text(checked_source, encoding="utf-8")
                for scope in ((), ("--declared-package",), ("--main-flow-only",)):
                    for quota in ((), ("--max-errors", "2"), ("--all-errors",)):
                        proc = subprocess.run([cli, "check", *scope, *quota], cwd=root,
                                              capture_output=True, timeout=20)
                        output = root / ".wosy/outputs/check"
                        files = {p.name: p.read_bytes() for p in output.glob("*.json")}
                        positive = b'{"type":{"kind":"i8"},"value":{"kind":"range","minimum":1,"maximum":127}}\n'
                        if "value > 1" in provider:
                            positive = positive.replace(b'"minimum":1', b'"minimum":2')
                        exact = b'{"type":{"kind":"i8"},"value":3}\n'
                        if "value + 1" in provider:
                            positive = positive.replace(b'"minimum":1,"maximum":127',
                                                        b'"minimum":2,"maximum":100')
                            exact = exact.replace(b'"value":3',b'"value":4')
                        if reached == 0 or (reached is None and scope == ("--main-flow-only",)):
                            expected = (0, b"", b"", {})
                        else:
                            expected = (195, b"", b"GROUP", {"sample.json": positive if reached is None else exact})
                        assert (proc.returncode, proc.stdout, proc.stderr, files) == expected, (
                            target, call, reached, qualified, scope, quota, proc, files
                        )
                        for p in output.glob("*.json"):
                            p.unlink()
                        count += 1
print(f"{count} exact projected lexical group result checks passed")


# Equal error directives reached through distinct nested provider arms
# still represent separate structural paths, even with equal return values.
with tempfile.TemporaryDirectory(prefix="dev3-grouped-distinct-paths-") as directory:
    root = Path(directory)
    (root / "src").mkdir()
    (root / "src/main.w").write_text(f"""%%start
(i8, i8)(i8) pair = fn(value) {{
    if (value > 0) {{
        if (value > 1) {{ 1, 1 }} else {{ 1, 1 }}
    }} else {{ 0, 0 }}
}};
unit(i8) audit = fn(input) {{
    i8 first, i8 second = pair(input);
    core.require(first == second, {report(194,"MIXED")});
    core.require(first <= 0, {report(195,"GROUP")});
}};
%%end""",encoding="utf-8")
    for target in ("native","wasm-wasip1"):
        (root / "wosy.toml").write_text(manifest.format(output=target), encoding="utf-8")
        for quota, expected in (((),b"GROUP"), (("--max-errors","2"),b"GROUPGROUP"),
                                (("--all-errors",),b"GROUPGROUP")):
            proc = subprocess.run([cli,"check",*quota],cwd=root,capture_output=True,timeout=20)
            assert (proc.returncode,proc.stdout,proc.stderr) == (195,b"",expected), (target,quota,proc)
print("6 exact nested structural path budget checks passed")


# Arguments are exact typed relations, not detached domains. Qualify the
# affine expression by the enclosing ordinary branch; positive outputs
# remain tied to that original input after renaming two destinations.
count = 0
with tempfile.TemporaryDirectory(prefix="dev3-affine-group-") as directory:
    root = Path(directory)
    (root / "src").mkdir()
    sample = root / "src/main.w"
    for target, assigned, offset, reached, compound in product(
        ("native", "wasm-wasip1"), (False, True), (1, -1), (None, 3, -4), (False, True)
    ):
        (root / "wosy.toml").write_text(manifest.format(output=target), encoding="utf-8")
        argument = "input + 2" if offset == 1 else "2 - input"
        guard = ("input > -120 && input < 120" if compound else
                 ("input < 120" if offset == 1 else "input > -120"))
        receiver = ("i8 first = 0; i8 second = 0; first, second = " if assigned
                    else "i8 first, i8 second = ")
        sample.write_text(f"""%%start
(i8, i8)(i8) pair = fn(value) {{ if (value > 0) {{ value, 1 }} else {{ 0, value }} }};
unit(i8) audit = fn(input) {{
    if ({guard}) {{
        {receiver}pair({argument});
        core.require(second <= first, {report(194, "MIXED-SHIFT")});
        core.require(first <= 0, {report(195, "SHIFTED", "first")});
    }};
}};
{"audit(" + str(reached) + ");" if reached is not None else ""}
%%end""",encoding="utf-8")
        out = root / ".wosy/outputs/check"
        for scope, quota in product(((), ("--main-flow-only",), ("--declared-package",)),
                                    ((), ("--max-errors", "2"), ("--all-errors",))):
            proc = subprocess.run([cli, "check", *scope, *quota], cwd=root, capture_output=True, timeout=20)
            files = {p.name: p.read_bytes() for p in out.glob("*.json")}
            if reached is None and scope == ("--main-flow-only",):
                expected = (0,b"",b"",{})
            elif reached is None:
                positive = b'{"type":{"kind":"i8"},"value":{"kind":"range","minimum":1,"maximum":121}}\n'
                expected = (195,b"",b"SHIFTED",{"sample.json":positive})
            else:
                point = offset * reached + 2
                positive = f'{{"type":{{"kind":"i8"}},"value":{point}}}\n'.encode()
                expected = ((195,b"",b"SHIFTED",{"sample.json":positive}) if point > 0
                            else (0,b"",b"",{}))
            assert (proc.returncode, proc.stdout, proc.stderr, files) == expected, (
                target, assigned, offset, reached, compound, scope, quota, proc, files
            )
            for p in out.glob("*.json"):
                p.unlink()
            count += 1
print(f"{count} exact affine input grouped receipts")

# A directive inside the provider is interpreted by the normal checker.
# Require reports but returns its whole row; Narrow rejects its failed row.
with tempfile.TemporaryDirectory(prefix="dev3-group-active-obligations-") as directory:
    root = Path(directory)
    (root / "src").mkdir()
    for target, directive, assigned, reached in product(("native","wasm-wasip1"),
                                     ("require","narrow"), (False,True), (None,-1,2)):
        (root/"wosy.toml").write_text(manifest.format(output=target),encoding="utf-8")
        receiver = ("i8 first = 0; i8 second = 0; first, second = " if assigned
                    else "i8 first, i8 second = ")
        (root/"src/main.w").write_text(f"""%%start
(i8, i8)(i8) pair = fn(value) {{
    core.{directive}(value > 0, {report(190,"INNER")});
    value, value
}};
unit(i8) audit = fn(input) {{
    {receiver}pair(input);
    core.require(first == second, {report(194,"MIXED")});
    core.require(second > 0, {report(195,"RETURNED-NEGATIVE")});
}};
{"audit("+str(reached)+");" if reached is not None else ""}
%%end""",encoding="utf-8")
        for scope,quota in product(((),("--main-flow-only",),("--declared-package",)),
                                    ((),("--max-errors","2"),("--all-errors",))):
            proc=subprocess.run([cli,"check",*scope,*quota],cwd=root,
                                capture_output=True,timeout=20)
            if reached == 2 or (reached is None and
                (scope == ("--main-flow-only",) or directive == "narrow")):
                expected = (0,b"",b"")
            elif directive == "narrow" or not quota:
                expected = (190,b"",b"INNER")
            elif reached is None:
                # Both independently entered provider and unused caller
                # roots observe the directive through different histories.
                expected = (190,b"",b"INNERINNER" if quota == ("--max-errors","2")
                            else b"INNERINNERRETURNED-NEGATIVE")
            else:
                expected = (190,b"",b"INNERRETURNED-NEGATIVE")
            assert (proc.returncode,proc.stdout,proc.stderr) == expected, (target,directive,assigned,reached,scope,quota,proc)
print("216 exact grouped callee obligation checks passed")

# Per-formal constraints at the callee must narrow the right original
# coordinates, including a pair of arguments that aliases the same input.
with tempfile.TemporaryDirectory(prefix="dev3-group-two-formal-obligations-") as directory:
    root=Path(directory)
    (root/"src").mkdir()
    out=root/".wosy/outputs/check"
    count=0
    for target,aliased,reached in product(("native","wasm-wasip1"),(False,True),
                                          (None,(-1,2),(2,-1),(2,3))):
        (root/"wosy.toml").write_text(manifest.format(output=target),encoding="utf-8")
        args="left, left" if aliased else "left, right"
        relation="second == first && right == right" if aliased else "second > 0"
        reached_source="" if reached is None else f"audit({reached[0]}, {reached[1]});"
        (root/"src/main.w").write_text(f"""%%start
(i8,i8,i8)(i8,i8) pair = fn(a,b) {{
    core.narrow(a > 0, {report(190,"FIRST-DOMAIN")});
    core.narrow(b > 0, {report(191,"SECOND-DOMAIN")});
    a, b, a
}};
unit(i8,i8) audit = fn(left,right) {{
    i8 first,i8 second,i8 third = pair({args});
    core.require(first == third && {relation}, {report(194,"LOST-CORRELATION")});
    core.require(first <= 0, {report(195,"RESULT","first")});
}};
{reached_source}
%%end""",encoding="utf-8")
        for scope,quota in product(((),("--main-flow-only",),("--declared-package",)),
                                   ((),("--max-errors","2"),("--all-errors",))):
            proc=subprocess.run([cli,"check",*scope,*quota],cwd=root,
                                capture_output=True,timeout=20)
            files={p.name:p.read_bytes() for p in out.glob("*.json")}
            if reached is None and scope==("--main-flow-only",):
                expected=(0,b"",b"",{})
            elif reached is not None and reached[0]<0:
                expected=(190,b"",b"FIRST-DOMAIN",{})
            elif reached is not None and reached[1]<0 and not aliased:
                expected=(191,b"",b"SECOND-DOMAIN",{})
            else:
                sample=(b'{"type":{"kind":"i8"},"value":{"kind":"range","minimum":1,"maximum":127}}\n'
                        if reached is None else b'{"type":{"kind":"i8"},"value":2}\n')
                expected=(195,b"",b"RESULT",{"sample.json":sample})
            assert (proc.returncode,proc.stdout,proc.stderr,files)==expected, (target,aliased,reached,scope,quota,proc,files)
            for p in out.glob("*.json"): p.unlink()
            count+=1
print(f"{count} exact grouped obligation checks preserve multiple original coordinates")

# Check branch-local obligations before the grouped return, not at all sites
# with the same argument names. A Negative condition skips the narrowed arm.
with tempfile.TemporaryDirectory(prefix="dev3-grouped-branch-obligations-") as directory:
    root=Path(directory)
    (root/"src").mkdir()
    out=root/".wosy/outputs/check"
    count=0
    for target,reached in product(("native","wasm-wasip1"), (None,-2,1,2)):
        (root/"wosy.toml").write_text(manifest.format(output=target),encoding="utf-8")
        reached_source="" if reached is None else f"audit({reached});"
        (root/"src/main.w").write_text(f"""%%start
(i8,i8)(i8) pair = fn(a) {{
    if (a > 0) {{
        core.narrow(a > 1, {report(190,"ARM-PRUNED")});
    }};
    a, a
}};
unit(i8) audit = fn(input) {{
    i8 first,i8 second = pair(input);
    core.require(first == second, {report(194,"MIXED-ARMS")});
    core.require(first <= 0, {report(195,"RETURNED","first")});
}};
{reached_source}
%%end""",encoding="utf-8")
        for scope,quota in product(((),("--main-flow-only",),("--declared-package",)),
                                   ((),("--max-errors","2"),("--all-errors",))):
            proc=subprocess.run([cli,"check",*scope,*quota],cwd=root,capture_output=True,timeout=20)
            files={p.name:p.read_bytes() for p in out.glob("*.json")}
            if reached==-2 or (reached is None and scope==("--main-flow-only",)):
                expected=(0,b"",b"",{})
            elif reached==1:
                expected=(190,b"",b"ARM-PRUNED",{})
            else:
                sample=(b'{"type":{"kind":"i8"},"value":{"kind":"range","minimum":2,"maximum":127}}\n'
                        if reached is None else b'{"type":{"kind":"i8"},"value":2}\n')
                expected=(195,b"",b"RETURNED",{"sample.json":sample})
            assert (proc.returncode,proc.stdout,proc.stderr,files)==expected,(target,reached,scope,quota,proc,files)
            for p in out.glob("*.json"): p.unlink()
            count+=1
print(f"{count} exact grouped branch obligation checks passed")

# A callee narrow on a computed argument must refine the original input,
# not a detached range, and all attached outputs retain that relationship.
with tempfile.TemporaryDirectory(prefix="dev3-computed-group-obligations-") as directory:
    root=Path(directory); (root/"src").mkdir()
    out=root/".wosy/outputs/check"
    count=0
    for target,assigned,reached in product(("native","wasm-wasip1"), (False,True),(None,-2,0)):
        (root/"wosy.toml").write_text(manifest.format(output=target),encoding="utf-8")
        receiver=("i8 first=0; i8 second=0; first,second=" if assigned else "i8 first,i8 second=")
        launcher="" if reached is None else f"audit({reached});"
        (root/"src/main.w").write_text(f"""%%start
(i8,i8)(i8,i8) pair = fn(a,b) {{
    core.narrow(a > 0, {report(190,"INPUT-PRUNED")});
    a,b
}};
unit(i8) audit = fn(input) {{
    if (input < 120) {{
        {receiver}pair(input+2,input);
        core.require(first > second, {report(194,"DETACHED")});
        core.require(first <= 0, {report(195,"ATTACHED","first")});
    }};
}};
{launcher}
%%end""",encoding="utf-8")
        for scope,quota in product(((),("--main-flow-only",),("--declared-package",)),
                                   ((),("--max-errors","2"),("--all-errors",))):
            proc=subprocess.run([cli,"check",*scope,*quota],cwd=root,capture_output=True,timeout=20)
            files={p.name:p.read_bytes() for p in out.glob("*.json")}
            if reached is None and scope==("--main-flow-only",):
                expected=(0,b"",b"",{})
            elif reached==-2:
                expected=(190,b"",b"INPUT-PRUNED",{})
            else:
                value=(b'{"type":{"kind":"i8"},"value":{"kind":"range","minimum":1,"maximum":121}}\n'
                       if reached is None else b'{"type":{"kind":"i8"},"value":2}\n')
                expected=(195,b"",b"ATTACHED",{"sample.json":value})
            assert (proc.returncode,proc.stdout,proc.stderr,files)==expected, (target,assigned,reached,scope,quota,proc,files)
            for p in out.glob("*.json"): p.unlink()
            count+=1
print(f"{count} exact computed input obligations reattach to the original coordinate")

# Wider ordinary groups must preserve one formal per typed argument, even
# when the same caller value fills distinct slots around an exact literal.
with tempfile.TemporaryDirectory(prefix="dev3-wide-group-obligations-") as directory:
    root=Path(directory); (root/"src").mkdir()
    out=root/".wosy/outputs/check"
    count=0
    for target,assigned,reached in product(("native","wasm-wasip1"),(False,True),(None,-2,2)):
        (root/"wosy.toml").write_text(manifest.format(output=target),encoding="utf-8")
        receiver=("i8 first=0; i8 second=0; i8 third=0; first,second,third=" if assigned else "i8 first,i8 second,i8 third=")
        launcher="" if reached is None else f"audit({reached});"
        (root/"src/main.w").write_text(f"""%%start
(i8,i8,i8)(i8,i8,i8) pack = fn(a,b,c) {{
    core.narrow(a > 0, {report(190,"INPUT-PRUNED")});
    core.narrow(b > 0, {report(191,"SECOND-PRUNED")});
    core.narrow(c > 0, {report(192,"THIRD-PRUNED")});
    a,b,c
}};
unit(i8) audit = fn(input) {{
    {receiver}pack(input,7,input);
    core.require(first == third, {report(194,"DETACHED")});
    core.require(second == 7, {report(196,"MIDDLE")});
    core.require(first <= 0, {report(195,"ATTACHED","first")});
}};
{launcher}
%%end""",encoding="utf-8")
        for scope,quota in product(((),("--main-flow-only",),("--declared-package",)),
                                   ((),("--max-errors","2"),("--all-errors",))):
            proc=subprocess.run([cli,"check",*scope,*quota],cwd=root,capture_output=True,timeout=20)
            files={p.name:p.read_bytes() for p in out.glob("*.json")}
            if reached is None and scope==("--main-flow-only",):
                expected=(0,b"",b"",{})
            elif reached==-2:
                expected=(190,b"",b"INPUT-PRUNED",{})
            else:
                value=(b'{"type":{"kind":"i8"},"value":{"kind":"range","minimum":1,"maximum":127}}\n'
                       if reached is None else b'{"type":{"kind":"i8"},"value":2}\n')
                expected=(195,b"",b"ATTACHED",{"sample.json":value})
            assert (proc.returncode,proc.stdout,proc.stderr,files)==expected, (target,assigned,reached,scope,quota,proc,files)
            for p in out.glob("*.json"): p.unlink()
            count+=1
print(f"{count} exact wide group obligations preserve typed coordinates")

# A vector-return conditional must preserve only its actual branch receipt.
# An emptied arm records its own failure but never invents caller values.
with tempfile.TemporaryDirectory(prefix="dev3-terminal-group-obligations-") as directory:
    root=Path(directory); (root/"src").mkdir()
    out=root/".wosy/outputs/check"
    count=0
    for target,reached,top in product(("native","wasm-wasip1"),(None,-2,1,3),(False,True)):
        if top and reached is None: continue
        (root/"wosy.toml").write_text(manifest.format(output=target),encoding="utf-8")
        consumer=f"""i8 first,i8 second=pack({'input' if not top else reached});
    core.require(first == second, {report(194,"MIXED")});
    core.require(first <= 0, {report(195,"POSITIVE","first")});"""
        if not top:
            consumer=f"""unit(i8) audit=fn(input) {{
    {consumer}
}};
{"" if reached is None else f"audit({reached});"}"""
        (root/"src/main.w").write_text(f"""%%start
(i8,i8)(i8) pack=fn(a) {{
    if (a > 0) {{
        core.narrow(a > 2, {report(190,"ARM-PRUNED")});
        a,a
    }} else {{
        0,0
    }}
}};
{consumer}
%%end""",encoding="utf-8")
        for scope,quota in product(((),("--main-flow-only",),("--declared-package",)),
                                   ((),("--max-errors","2"),("--all-errors",))):
            proc=subprocess.run([cli,"check",*scope,*quota],cwd=root,capture_output=True,timeout=20)
            files={p.name:p.read_bytes() for p in out.glob("*.json")}
            if reached==-2 or (reached is None and scope==("--main-flow-only",)):
                expected=(0,b"",b"",{})
            elif reached==1:
                expected=(190,b"",b"ARM-PRUNED",{})
            else:
                value=(b'{"type":{"kind":"i8"},"value":{"kind":"range","minimum":3,"maximum":127}}\n'
                       if reached is None else b'{"type":{"kind":"i8"},"value":3}\n')
                expected=(195,b"",b"POSITIVE",{"sample.json":value})
            assert (proc.returncode,proc.stdout,proc.stderr,files)==expected, (target,reached,top,scope,quota,proc,files)
            for p in out.glob("*.json"): p.unlink()
            count+=1
print(f"{count} exact returning branches keep their narrow and output receipt together")

# Compute each accepted output against the narrowed provider row, then
# attach both results to the original common coordinate at the caller.
with tempfile.TemporaryDirectory(prefix="dev3-computed-group-result-") as directory:
    root=Path(directory); (root/"src").mkdir()
    out=root/".wosy/outputs/check"
    count=0
    for target,transformed,reached in product(("native","wasm-wasip1"),(False,True),(None,0,2,120)):
        (root/"wosy.toml").write_text(manifest.format(output=target),encoding="utf-8")
        launcher="" if reached is None else f"audit({reached});"
        (root/"src/main.w").write_text(f"""%%start
(i8,i8)(i8) pack=fn(a) {{
    core.narrow(a > 0, {report(190,"LOWER")});
    core.narrow(a < 120, {report(191,"UPPER")});
    {"i8 intermediate=a+1; intermediate+1" if transformed else "a+1"},a
}};
unit(i8) audit=fn(input) {{
    i8 first,i8 second=pack(input);
    core.require(first > second, {report(194,"DETACHED")});
    core.require(first <= 0, {report(195,"ATTACHED","first")});
}};
{launcher}
%%end""",encoding="utf-8")
        for scope,quota in product(((),("--main-flow-only",),("--declared-package",)),
                                   ((),("--max-errors","2"),("--all-errors",))):
            proc=subprocess.run([cli,"check",*scope,*quota],cwd=root,capture_output=True,timeout=20)
            files={p.name:p.read_bytes() for p in out.glob("*.json")}
            if reached is None and scope==("--main-flow-only",):
                expected=(0,b"",b"",{})
            elif reached==0:
                expected=(190,b"",b"LOWER",{})
            elif reached==120:
                expected=(191,b"",b"UPPER",{})
            else:
                value=((b'{"type":{"kind":"i8"},"value":{"kind":"range","minimum":%d,"maximum":%d}}\n' %
                        (3,121) if transformed else
                        b'{"type":{"kind":"i8"},"value":{"kind":"range","minimum":2,"maximum":120}}\n')
                       if reached is None else
                       b'{"type":{"kind":"i8"},"value":%d}\n' % (4 if transformed else 3))
                expected=(195,b"",b"ATTACHED",{"sample.json":value})
            assert (proc.returncode,proc.stdout,proc.stderr,files)==expected, (target,transformed,reached,scope,quota,proc,files)
            for p in out.glob("*.json"): p.unlink()
            count+=1
print(f"{count} exact computed output slots retain their narrowed input origin")

# A zero-argument provider has one activation, not zero proof rows.
with tempfile.TemporaryDirectory(prefix="dev3-nullary-group-result-") as directory:
    root=Path(directory); (root/"src").mkdir()
    count=0
    for target,operation,top in product(("native","wasm-wasip1"),("require","narrow"),(False,True)):
        (root/"wosy.toml").write_text(manifest.format(output=target),encoding="utf-8")
        consumer=f"""i8 first,i8 second=pack();
core.require(first < second,{report(194,"RESULT-MIXED")});
core.require(first <= 0,{report(195,"RESULT")});"""
        if not top:
            consumer=f"""unit() audit=fn() {{
{consumer}
}};
audit();"""
        (root/"src/main.w").write_text(f"""%%start
(i8,i8)() pack=fn() {{
    core.{operation}(false,{report(190,"INTERNAL")});
    2,3
}};
{consumer}
%%end""",encoding="utf-8")
        for scope,quota in product(((),("--main-flow-only",),("--declared-package",)),
                                   ((),("--max-errors","2"),("--all-errors",))):
            proc=subprocess.run([cli,"check",*scope,*quota],cwd=root,capture_output=True,timeout=20)
            expected = (190,b"",b"INTERNAL" if (not quota or operation=="narrow") else b"INTERNALRESULT")
            assert (proc.returncode,proc.stdout,proc.stderr)==expected, (target,operation,top,scope,quota,proc)
            count+=1
print(f"{count} exact checks visit and publish only surviving nullary result vectors")
with tempfile.TemporaryDirectory(prefix="dev3-wide-group-obligations-") as directory:
    root=Path(directory); (root/"src").mkdir()
    out=root/".wosy/outputs/check"
    count=0
    for target,assigned,reached in product(("native","wasm-wasip1"),(False,),(-2,2)):
        (root/"wosy.toml").write_text(manifest.format(output=target),encoding="utf-8")
        receiver=("i8 first=0; i8 second=0; i8 third=0; first,second,third=" if assigned else "i8 first,i8 second,i8 third=")
        launcher="" if reached is None else f"audit({reached});"
        (root/"src/main.w").write_text(f"""%%start
(i8,i8,i8)(i8,i8,i8) pack = fn(a,b,c) {{
    core.narrow(a > 0, {report(190,"INPUT-PRUNED")});
    core.narrow(b > 0, {report(191,"SECOND-PRUNED")});
    core.narrow(c > 0, {report(192,"THIRD-PRUNED")});
    a,b,c
}};
{receiver}pack({reached},7,{reached});
    core.require(first == third, {report(194,"DETACHED")});
    core.require(second == 7, {report(196,"MIDDLE")});
    core.require(first <= 0, {report(195,"ATTACHED","first")});
%%end""",encoding="utf-8")
        for scope,quota in product(((),("--main-flow-only",),("--declared-package",)),
                                   ((),("--max-errors","2"),("--all-errors",))):
            proc=subprocess.run([cli,"check",*scope,*quota],cwd=root,capture_output=True,timeout=20)
            files={p.name:p.read_bytes() for p in out.glob("*.json")}
            if reached is None and scope==("--main-flow-only",):
                expected=(0,b"",b"",{})
            elif reached==-2:
                expected=(190,b"",b"INPUT-PRUNED",{})
            else:
                value=(b'{"type":{"kind":"i8"},"value":{"kind":"range","minimum":1,"maximum":127}}\n'
                       if reached is None else b'{"type":{"kind":"i8"},"value":2}\n')
                expected=(195,b"",b"ATTACHED",{"sample.json":value})
            assert (proc.returncode,proc.stdout,proc.stderr,files)==expected, (target,assigned,reached,scope,quota,proc,files)
            for p in out.glob("*.json"): p.unlink()
            count+=1
print(f"{count} exact module-scope wide group obligations preserve typed coordinates")
# Mixed typed outputs stay jointly selected when a provider prunes a branch.
with tempfile.TemporaryDirectory(prefix="dev3-mixed-return-receipt-") as directory:
    root=Path(directory); (root/"src").mkdir()
    count=0
    for target,reached in product(("native","wasm-wasip1"), (None,-2,0,2)):
        (root/"wosy.toml").write_text(manifest.format(output=target),encoding="utf-8")
        launcher="" if reached is None else f"audit({reached});"
        (root/"src/main.w").write_text(f"""%%start
(i8,bool,i8,bool)(i8) pack=fn(a) {{
    core.narrow(a >= 0, {report(190,"PRUNED")});
    if (a > 0) {{
        a,true,a,false
    }} else {{
        0,false,0,true
    }}
}};
unit(i8) audit=fn(input) {{
    i8 first,bool yes,i8 third=pack(input);
    if (yes) {{
        core.require(first > 0, {report(194,"MIXED")});
    }} else {{
        core.require(first == 0, {report(196,"MIXED")});
    }};
    core.require(first == third, {report(197,"DETACHED")});
    core.require(first <= 0, {report(195,"POSITIVE")});
}};
{launcher}
%%end""",encoding="utf-8")
        for scope,quota in product(((),("--main-flow-only",),("--declared-package",)),
                                   ((),("--max-errors","2"),("--all-errors",))):
            proc=subprocess.run([cli,"check",*scope,*quota],cwd=root,capture_output=True,timeout=20)
            if reached == 0 or (reached is None and scope==("--main-flow-only",)):
                expected=(0,b"",b"")
            elif reached == -2:
                expected=(190,b"",b"PRUNED")
            else:
                expected=(195,b"",b"POSITIVE")
            assert (proc.returncode,proc.stdout,proc.stderr)==expected, (target,reached,scope,quota,proc)
            count+=1
print(f"{count} mixed typed group checks retained all declared output slots")

# Mixed typed outputs stay jointly selected when a provider prunes a branch.
with tempfile.TemporaryDirectory(prefix="dev3-mixed-return-receipt-") as directory:
    root=Path(directory); (root/"src").mkdir()
    out=root/".wosy/outputs/check"
    count=0
    for target,reached in product(("native","wasm-wasip1"), (None,-2,0,2)):
        (root/"wosy.toml").write_text(manifest.format(output=target),encoding="utf-8")
        launcher="" if reached is None else f"audit({reached});"
        (root/"src/main.w").write_text(f"""%%start
(i8,bool,i8,bool)(i8) pack=fn(a) {{
    core.narrow(a >= 0, {report(190,"PRUNED")});
    if (a > 0) {{
        a,true,a,false
    }} else {{
        0,false,0,true
    }}
}};
unit(i8) audit=fn(input) {{
    i8 first,bool yes,i8 third=pack(input);
    if (yes) {{
        core.require(first > 0, {report(194,"MIXED")});
    }} else {{
        core.require(first == 0, {report(196,"MIXED")});
    }};
    core.require(first == third, {report(197,"DETACHED")});
    core.require(first <= 0, {report(195,"POSITIVE","yes")});
}};
{launcher}
%%end""",encoding="utf-8")
        for scope,quota in product(((),("--main-flow-only",),("--declared-package",)),
                                   ((),("--max-errors","2"),("--all-errors",))):
            proc=subprocess.run([cli,"check",*scope,*quota],cwd=root,capture_output=True,timeout=20)
            if reached == 0 or (reached is None and scope==("--main-flow-only",)):
                expected=(0,b"",b"")
            elif reached == -2:
                expected=(190,b"",b"PRUNED")
            else:
                expected=(195,b"",b"POSITIVE")
            assert (proc.returncode,proc.stdout,proc.stderr)==expected, (target,reached,scope,quota,proc)
            files={p.name:p.read_bytes() for p in out.glob("*.json")}
            expected_files={"sample.json":b'{"type":{"kind":"bool"},"value":true}\n'} if expected[0]==195 else {}
            assert files==expected_files,(target,reached,scope,quota,files)
            for p in out.glob("*.json"): p.unlink()
            count+=1
print(f"{count} mixed typed group checks published the actual Boolean witness")

# A captured return may use the newly written local without changing
# the caller value from which the local was originally copied.
with tempfile.TemporaryDirectory(prefix="dev3-computed-group-result-") as directory:
    root=Path(directory); (root/"src").mkdir()
    out=root/".wosy/outputs/check"
    count=0
    for target,transformed,reached in product(("native","wasm-wasip1"),(False,),(None,0,2,120)):
        (root/"wosy.toml").write_text(manifest.format(output=target),encoding="utf-8")
        launcher="" if reached is None else f"audit({reached});"
        (root/"src/main.w").write_text(f"""%%start
(i8,i8)(i8) pack=fn(a) {{
    core.narrow(a > 0, {report(190,"LOWER")});
    core.narrow(a < 120, {report(191,"UPPER")});
    i8 slot=a;
    slot=4;
    slot,a
}};
unit(i8) audit=fn(input) {{
    i8 first,i8 second=pack(input);
    core.require(first == 4, {report(194,"STALE-LOCAL")});
    core.require(input == second, {report(197,"INPUT-CHANGED")});
    core.require(second <= 0, {report(195,"ATTACHED","second")});
}};
{launcher}
%%end""",encoding="utf-8")
        for scope,quota in product(((),("--main-flow-only",),("--declared-package",)),
                                   ((),("--max-errors","2"),("--all-errors",))):
            proc=subprocess.run([cli,"check",*scope,*quota],cwd=root,capture_output=True,timeout=20)
            files={p.name:p.read_bytes() for p in out.glob("*.json")}
            if reached is None and scope==("--main-flow-only",):
                expected=(0,b"",b"",{})
            elif reached==0:
                expected=(190,b"",b"LOWER",{})
            elif reached==120:
                expected=(191,b"",b"UPPER",{})
            else:
                value=((b'{"type":{"kind":"i8"},"value":{"kind":"range","minimum":%d,"maximum":%d}}\n' %
                        (3,121) if transformed else
                        b'{"type":{"kind":"i8"},"value":{"kind":"range","minimum":1,"maximum":119}}\n')
                       if reached is None else
                       b'{"type":{"kind":"i8"},"value":%d}\n' % (4 if transformed else 2))
                expected=(195,b"",b"ATTACHED",{"sample.json":value})
            assert (proc.returncode,proc.stdout,proc.stderr,files)==expected, (target,transformed,reached,scope,quota,proc,files)
            for p in out.glob("*.json"): p.unlink()
            count+=1
print(f"{count} exact grouped receipts preserve typed local writes and the original entry")

# A formal is a local value at the provider. Replacing it must not change
# what the caller passed or what an ordinary saved copy of the formal holds.
with tempfile.TemporaryDirectory(prefix="dev3-computed-group-result-") as directory:
    root=Path(directory); (root/"src").mkdir()
    out=root/".wosy/outputs/check"
    count=0
    for target,transformed,reached in product(("native","wasm-wasip1"),(False,),(None,0,2,120)):
        (root/"wosy.toml").write_text(manifest.format(output=target),encoding="utf-8")
        launcher="" if reached is None else f"audit({reached});"
        (root/"src/main.w").write_text(f"""%%start
(i8,i8)(i8) pack=fn(a) {{
    core.narrow(a > 0, {report(190,"LOWER")});
    core.narrow(a < 120, {report(191,"UPPER")});
    i8 old=a;
    a=4;
    core.narrow(a == 4, {report(196,"CURRENT-FORMAL")});
    a,old
}};
unit(i8) audit=fn(input) {{
    i8 first,i8 second=pack(input);
    core.require(first == 4, {report(194,"STALE-LOCAL")});
    core.require(input == second, {report(197,"INPUT-CHANGED")});
    core.require(second <= 0, {report(195,"ATTACHED","second")});
}};
{launcher}
%%end""",encoding="utf-8")
        for scope,quota in product(((),("--main-flow-only",),("--declared-package",)),
                                   ((),("--max-errors","2"),("--all-errors",))):
            proc=subprocess.run([cli,"check",*scope,*quota],cwd=root,capture_output=True,timeout=20)
            files={p.name:p.read_bytes() for p in out.glob("*.json")}
            if reached is None and scope==("--main-flow-only",):
                expected=(0,b"",b"",{})
            elif reached==0:
                expected=(190,b"",b"LOWER",{})
            elif reached==120:
                expected=(191,b"",b"UPPER",{})
            else:
                value=((b'{"type":{"kind":"i8"},"value":{"kind":"range","minimum":%d,"maximum":%d}}\n' %
                        (3,121) if transformed else
                        b'{"type":{"kind":"i8"},"value":{"kind":"range","minimum":1,"maximum":119}}\n')
                       if reached is None else
                       b'{"type":{"kind":"i8"},"value":%d}\n' % (4 if transformed else 2))
                expected=(195,b"",b"ATTACHED",{"sample.json":value})
            assert (proc.returncode,proc.stdout,proc.stderr,files)==expected, (target,transformed,reached,scope,quota,proc,files)
            for p in out.glob("*.json"): p.unlink()
            count+=1
print(f"{count} exact grouped receipts preserve formal overwrites and pre-write aliases without rewriting the original entry")

# Module-scope consumers receive the original scalar alongside the replacement.
with tempfile.TemporaryDirectory(prefix="dev3-module-formal-receipt-") as directory:
    root=Path(directory); (root/"src").mkdir()
    out=root/".wosy/outputs/check"
    count=0
    for target,point in product(("native","wasm-wasip1"),(-2,2,120)):
        (root/"wosy.toml").write_text(manifest.format(output=target),encoding="utf-8")
        (root/"src/main.w").write_text(f'''%%start
(i8,i8)(i8) pack=fn(a) {{
    core.narrow(a > 0, {report(190,"LOWER")});
    core.narrow(a < 120, {report(191,"UPPER")});
    i8 old=a;
    a=4;
    core.narrow(a == 4, {report(196,"CURRENT-FORMAL")});
    a,old
}};
i8 first,i8 second=pack({point});
core.require(first == 4, {report(194,"STALE-LOCAL")});
core.require(second == {point}, {report(197,"INPUT-CHANGED")});
core.require(second <= 0, {report(195,"ATTACHED","second")});
%%end''',encoding="utf-8")
        for scope,quota in product(((),("--main-flow-only",),("--declared-package",)),
                                   ((),("--max-errors","2"),("--all-errors",))):
            proc=subprocess.run([cli,"check",*scope,*quota],cwd=root,capture_output=True,timeout=20)
            files={p.name:p.read_bytes() for p in out.glob("*.json")}
            if point<0: expected=(190,b"",b"LOWER",{})
            elif point==120: expected=(191,b"",b"UPPER",{})
            else: expected=(195,b"",b"ATTACHED",{"sample.json":b'{"type":{"kind":"i8"},"value":2}\n'})
            assert (proc.returncode,proc.stdout,proc.stderr,files)==expected, (target,point,scope,quota,proc,files)
            for p in out.glob("*.json"): p.unlink()
            count+=1
print(f"{count} exact module-scope formal writes preserve the returned original scalar")
