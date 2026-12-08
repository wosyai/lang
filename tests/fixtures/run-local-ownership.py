"""Run public build/run regressions with a Linux wosy CLI, clang, wasm-ld and wasmtime on PATH."""
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

# Reuse the project's two-target LLVM builders and runners.
PROJECT = Path(__file__).resolve().parent / "build/checked_access_release/project"
TYPES = """
struct Cell { u8 value; }
struct Pair { u8 left; u8 right; }
struct Holder { Cell cell; u8 other; }
struct copy Point { u8 value; }
"""
TAKE_CELL = """
u8(*!Holder) take_cell = fn(whole) {
    Cell taken = (*whole).cell;
    taken.value
};
"""

# Each positive case runs with both values of its control-flow input.
VALID = {
    "scalar and opt-in struct copy": ("""
        u8 value = 2;
        u8 copy_value = value;
        Point point = { .value = 3; };
        Point copied = point;
        value = 5;
        point.value = 7;
        value + copy_value + point.value + copied.value
    """, 17, 17),
    "whole move and replacement": ("""
        Cell first = { .value = 2; };
        Cell next = first;
        first = { .value = 7; };
        next.value + first.value
    """, 9, 9),
    "guarded nominal move can be borrowed through its installed owner": ("""
        Cell initialized =? { .value = 7; };
        if (&initialized == null) { 0 } else {
            Cell moved = initialized;
            *Cell read = &moved;
            u8 observed = (*read).value;
            moved.value = 11;
            observed + moved.value
        }
    """, 18, 18),
    "explicit retirement consumes an installed guarded nominal owner": ("""
        Cell initialized =? { .value = 7; };
        if (&initialized == null) { 0 } else {
            Cell moved = initialized;
            *Cell reader = &moved;
            u8 observed = (*reader).value;
            core.free(&moved);
            observed
        }
    """, 7, 7),
    "named whole loan retires the original guarded nominal owner": ("""
        Cell initialized =? { .value = 7; };
        if (&initialized == null) { 0 } else {
            *Cell reader = &initialized;
            u8 observed = (*reader).value;
            core.free(reader);
            observed
        }
    """, 7, 7),
    "opposite guarded arms can retire through a name or direct address": ("""
        Cell initialized =? { .value = 7; };
        if (&initialized == null) { 0 } else {
            *Cell reader = &initialized;
            u8 observed = (*reader).value;
            if (flag) { core.free(reader); } else { core.free(&initialized); };
            observed
        }
    """, 7, 7),
    "named loan retires its exact installed guarded nominal owner": ("""
        Cell initialized =? { .value = 7; };
        if (&initialized == null) { 0 } else {
            Cell moved = initialized;
            *Cell reader = &moved;
            u8 observed = (*reader).value;
            core.free(reader);
            observed
        }
    """, 7, 7),
    "guarded nominal move keeps one backing through a chain of lexical owners": ("""
        Cell initialized =? { .value = 7; };
        if (&initialized == null) { 0 } else {
            Cell middle = initialized;
            Cell last = middle;
            *Cell reader = &last;
            (*reader).value
        }
    """, 7, 7),
    "reassign moved field before whole shared borrow": ("""
        Holder item = { .cell = { .value = 2; }; .other = 5; };
        Cell saved = item.cell;
        item.cell = { .value = 7; };
        *Holder view = &item;
        u8 other = (*view).other;
        Holder restored = item;
        Cell field = restored.cell;
        other + field.value + saved.value
    """, 14, 14),
    "replace entire aggregate before whole exclusive borrow": ("""
        Holder item = { .cell = { .value = 2; }; .other = 5; };
        Cell saved = item.cell;
        item = { .cell = { .value = 3; }; .other = 7; };
        *!Holder view = &!item;
        (*view).other = 4;
        Holder restored = item;
        Cell field = restored.cell;
        field.value + restored.other + saved.value
    """, 9, 9),
    "nested move then restore before outer join": ("""
        Holder item = { .cell = { .value = 2; }; .other = 5; };
        u8 seen = 0;
        *Holder before = &item;
        seen = (*before).other;
        if (flag) {
            if (seen == 5) {
                Cell saved = item.cell;
                *u8 sibling = &item.other;
                seen = saved.value + *sibling;
                item.cell = { .value = 3; };
            };
        };
        *Holder after = &item;
        u8 other = (*after).other;
        Cell field = item.cell;
        seen + other + field.value
    """, 15, 12),
    "whole borrow in sibling of nested move": ("""
        Holder item = { .cell = { .value = 2; }; .other = 5; };
        u8 seen = 0;
        if (flag) {
            if (item.other == 5) { Cell saved = item.cell; seen = saved.value; };
        } else {
            *Holder view = &item;
            seen = (*view).other;
        };
        seen
    """, 2, 5),
    "nested whole move restored before later borrow": ("""
        Cell item = { .value = 2; };
        *Cell before = &item;
        u8 seen = (*before).value;
        if (flag) {
            if (seen == 2) {
                Cell saved = item;
                seen = saved.value;
                item = { .value = 7; };
            };
        } else {
            *Cell sibling = &item;
            seen = (*sibling).value;
        };
        *Cell after = &item;
        seen + (*after).value
    """, 9, 4),
    "restore compound field while sibling stays borrowed": ("""
        Holder item = { .cell = { .value = 2; }; .other = 5; };
        Cell saved = item.cell;
        *u8 sibling = &item.other;
        Cell replacement = { .value = 7; };
        item.cell = replacement;
        u8 side = *sibling;
        Cell rebuilt = item.cell;
        saved.value + side + rebuilt.value
    """, 14, 14),
    "shared copies and last use": ("""
        u8 value = 3;
        *u8 a = &value;
        *u8 b = a;
        u8 observed = *a + *b;
        value = 5;
        observed + value
    """, 11, 11),
    "exclusive transfer and last use": ("""
        u8 value = 3;
        *!u8 first = &!value;
        *!u8 next = first;
        *next = 7;
        u8 seen = *next;
        value = 8;
        value + seen
    """, 15, 15),
    "disjoint fields": ("""
        Pair pair = { .left = 2; .right = 3; };
        *u8 reader = &pair.left;
        *!u8 writer = &!pair.right;
        *writer = 7;
        *reader + *writer
    """, 9, 9),
    "move in one branch and restore at join": ("""
        Cell first = { .value = 2; };
        Cell next = { .value = 3; };
        if (flag) { next = first; };
        first = { .value = 5; };
        next.value + first.value
    """, 7, 8),
    "loan live in sibling only": ("""
        u8 value = 2;
        *u8 reader = &value;
        u8 seen = 0;
        if (flag) { value = 3; } else { seen = *reader; };
        value = 5;
        seen + value
    """, 5, 7),
    "joined exclusive reference": ("""
        u8 left = 2;
        u8 right = 3;
        *!u8 writer = null;
        if (flag) { writer = &!left; } else { writer = &!right; };
        u8 seen = *writer;
        left = 5;
        right = 7;
        left + right + seen
    """, 14, 15),
    "borrow after whole reinitialization": ("""
        Cell first = { .value = 2; };
        Cell next = first;
        first = { .value = 7; };
        *u8 reader = &first.value;
        next.value + *reader
    """, 9, 9),
    "borrow sibling after field move": ("""
        Holder item = { .cell = { .value = 2; }; .other = 5; };
        Cell next = item.cell;
        *u8 reader = &item.other;
        next.value + *reader
    """, 7, 7),
    "overwriting a reference kills its old loan": ("""
        u8 left = 2;
        u8 right = 3;
        *u8 reader = &left;
        reader = &right;
        left = 5;
        *reader + left
    """, 8, 8),
}

# Each rejection has a single ownership violation. Artifact construction must
# fail with an ownership diagnostic identifying the conflicting place or loan.
INVALID = {
    "named whole loan cannot retire the original guarded nominal owner before its last use": """
        Cell initialized =? { .value = 7; };
        if (&initialized == null) { 0 } else {
            *Cell reader = &initialized;
            core.free(reader);
            (*reader).value
        }
    """,
    "named loan cannot retire an installed guarded nominal owner before its last read": """
        Cell initialized =? { .value = 7; };
        if (&initialized == null) { 0 } else {
            Cell moved = initialized;
            *Cell reader = &moved;
            core.free(reader);
            (*reader).value
        }
    """,
    "explicit retirement of an installed guarded nominal owner rejects a live loan": """
        Cell initialized =? { .value = 7; };
        if (&initialized == null) { 0 } else {
            Cell moved = initialized;
            *Cell reader = &moved;
            core.free(&moved);
            (*reader).value
        }
    """,
    "intermediate owner is consumed by a second guarded nominal move": """
        Cell initialized =? { .value = 7; };
        if (&initialized == null) { 0 } else {
            Cell middle = initialized;
            Cell last = middle;
            middle.value + last.value
        }
    """,
    "guarded nominal successor cannot be written while shared borrow is live": """
        Cell initialized =? { .value = 7; };
        if (&initialized == null) { 0 } else {
            Cell moved = initialized;
            *Cell reader = &moved;
            moved.value = 11;
            (*reader).value
        }
    """,
    "read moved owner": """
        Cell first = { .value = 1; };
        Cell next = first;
        next.value + first.value
    """,
    "borrow moved owner": """
        Cell first = { .value = 1; };
        Cell next = first;
        *Cell observer = &first;
        observer;
        next.value
    """,
    "borrow moved field exclusively": """
        Cell first = { .value = 1; };
        Cell saved = first;
        *!u8 observer = &!first.value;
        observer;
        saved.value
    """,
    "borrow a moved exclusive reference": """
        u8 value = 1;
        *!u8 first = &!value;
        *!u8 next = first;
        observer = &first;
        observer;
        *next
    """,
    "borrow an individually moved field": """
        Holder item = { .cell = { .value = 2; }; .other = 5; };
        Cell next = item.cell;
        *Cell reader = &item.cell;
        reader;
        next.value
    """,
    "whole shared borrow after field move": """
        Holder item = { .cell = { .value = 2; }; .other = 5; };
        Cell saved = item.cell;
        *Holder view = &item; # conflict
        view;
        saved.value
    """,
    "whole exclusive borrow after field move": """
        Holder item = { .cell = { .value = 2; }; .other = 5; };
        Cell saved = item.cell;
        *!Holder view = &!item; # conflict
        view;
        saved.value
    """,
    "outer join reached by nested field move": """
        Holder item = { .cell = { .value = 2; }; .other = 5; };
        *Holder before = &item;
        u8 seen = (*before).other;
        if (flag) {
            if (seen == 5) { Cell saved = item.cell; seen = saved.value; };
        } else {
            *Holder sibling = &item;
            seen = (*sibling).other;
        };
        *Holder after = &item; # conflict
        after;
        seen
    """,
    "nested restoration on only one path": """
        Holder item = { .cell = { .value = 2; }; .other = 5; };
        Cell saved = item.cell;
        if (flag) {
            if (saved.value == 2) { item.cell = { .value = 7; }; };
        };
        *Holder view = &item; # conflict
        view;
        saved.value
    """,
    "only the post-join occurrence follows a nested whole move": """
        Cell item = { .value = 2; };
        *Cell before = &item;
        u8 seen = (*before).value;
        if (flag) {
            if (seen == 2) { Cell saved = item; seen = saved.value; };
        } else {
            *Cell sibling = &item;
            seen = (*sibling).value;
        };
        *Cell after = &item; # conflict
        after;
        seen
    """,
    "field assignment transfers the replacement": """
        Holder item = { .cell = { .value = 2; }; .other = 5; };
        Cell replacement = { .value = 7; };
        item.cell = replacement;
        replacement.value + item.other
    """,
    "whole loan blocks a compound field write": """
        Holder item = { .cell = { .value = 2; }; .other = 5; };
        *Holder view = &item;
        item.cell = { .value = 3; };
        (*view).other
    """,
    "move with shared loan": """
        Cell first = { .value = 1; };
        *u8 observer = &first.value;
        Cell next = first;
        *observer + next.value
    """,
    "write during shared loan": """
        u8 value = 1;
        *u8 observer = &value;
        value = 2;
        *observer
    """,
    "read during exclusive loan": """
        u8 value = 1;
        *!u8 writer = &!value;
        u8 seen = value;
        *writer + seen
    """,
    "shared loan overlaps exclusive loan": """
        u8 value = 1;
        *u8 reader = &value;
        *!u8 writer = &!value;
        *reader + *writer
    """,
    "two exclusive loans": """
        u8 value = 1;
        *!u8 first = &!value;
        *!u8 second = &!value;
        *first + *second
    """,
    "reuse moved exclusive reference": """
        u8 value = 1;
        *!u8 first = &!value;
        *!u8 next = first;
        *first + *next
    """,
    "conditional move reaches join": """
        Cell first = { .value = 1; };
        if (flag) { Cell next = first; next.value; };
        first.value
    """,
    "borrow after conditional move": """
        Cell first = { .value = 1; };
        if (flag) { Cell next = first; next.value; };
        *Cell reader = &first;
        reader;
        1
    """,
    "joined loan may still access left": """
        u8 left = 2;
        u8 right = 3;
        *u8 reader = null;
        if (flag) { reader = &left; } else { reader = &right; };
        left = 5;
        *reader
    """,
}


def sibling_field_cases():
    declarations = "struct Siblings { Cell left; Cell right; }\n"
    setup = """
        Siblings item = { .left = { .value = 2; }; .right = { .value = 3; }; };
        u8 seen = 0;
    """
    move_left = "Cell first = item.left; seen = first.value;"
    move_right = "Cell second = item.right; seen = second.value;"
    restore_left = "item.left = { .value = 7; };"
    restore_right = "item.right = { .value = 11; };"
    whole = """
        *Siblings view = &item;
        view;
        Siblings rebuilt = item;
        Cell first_value = rebuilt.left;
        Cell second_value = rebuilt.right;
        seen + first_value.value + second_value.value
    """

    def branches(left, right):
        return setup + "if (flag) {\n" + left + "\n} else {\n" + right + "\n};\n"

    split = branches(move_left, move_right)
    tests = [
        ("intact sibling inside either arm", branches(
            move_left + " *Cell side = &item.right; seen = seen + (*side).value;",
            move_right + " *Cell side = &item.left; seen = seen + (*side).value;",
        ) + "seen", (5, 5)),
        ("whole borrow before restoration", split + "*Siblings view = &item; view; seen", None),
        ("restore left then right", split + restore_left + restore_right + whole, (20, 21)),
        ("restore right then left", split + restore_right + restore_left + whole, (20, 21)),
        ("restore moved field inside each arm", branches(
            move_left + restore_left, move_right + restore_right,
        ) + whole, (12, 16)),
        ("restore wrong field in one arm", branches(
            move_left + restore_left, move_right + restore_left,
        ) + "*Siblings view = &item; # conflict\nview; seen", None),
        ("replace whole value", split + """
            item = { .left = { .value = 13; }; .right = { .value = 17; }; };
        """ + whole, (32, 33)),
    ]
    for field, other, restore, value in (
        ("left", "right", restore_left, 7), ("right", "left", restore_right, 11),
    ):
        partial = split + restore + "\n"
        tests.extend([
            (f"borrow restored {field}", partial +
             f"*Cell view = &item.{field}; seen + (*view).value", (2 + value, 3 + value)),
            (f"borrow unrestored {other}", partial +
             f"*Cell view = &item.{other}; # conflict\nview; seen", None),
            (f"shared whole borrow after restoring only {field}", partial +
             "*Siblings view = &item; # conflict\nview; seen", None),
            (f"exclusive whole borrow after restoring only {field}", partial +
             "*!Siblings view = &!item; # conflict\nview; seen", None),
            (f"whole move after restoring only {field}", partial +
             "Siblings rebuilt = item; rebuilt; seen", None),
        ])
    return [("sibling join - " + name, body, expected, declarations)
            for name, body, expected in tests]


def check(cli, target, name, body, expected, declarations="",
          diagnostic="origin of conflicting place or loan"):
    source = f"%%start\n{TYPES}{declarations}\nu8(bool) inspect = fn(flag) {{\nflag;\n{body}\n}};\n"
    if expected is None:
        source += "inspect(true);\n"
    else:
        first, second = expected
        source += f"if (inspect(true) != {first} || inspect(false) != {second}) {{ core.system_panic(); }};\n"
    return check_source(cli, target, name, source + "%%end\n", expected is None, diagnostic)


def check_source(cli, target, name, source, reject=False,
                 diagnostic="origin of conflicting place or loan", modules=None):
    with tempfile.TemporaryDirectory(prefix="wosy-local-ownership-") as tmp:
        project = Path(tmp)
        shutil.copyfile(PROJECT / "wosy.toml", project / "wosy.toml")
        shutil.copytree(PROJECT / "scripts", project / "scripts")
        if reject:
            # A negative case must stop before the native or WASI builder runs.
            for builder in ("build-native", "build-wasm"):
                (project / "scripts" / builder).write_text(
                    'raise SystemExit("unexpected artifact builder invocation")\n'
                )
        (project / "src").mkdir()
        (project / "src/main.w").write_text(source.replace(" # conflict", ""))
        for filename, body in (modules or {}).items():
            (project / "src" / filename).write_text(body)
        build = subprocess.run([cli, "build", target], cwd=project, text=True, capture_output=True)
        if reject:
            # The whole-program owning-formal planner emits this precise
            # rejection after typed diagnostics, but still before emission.
            ownership_gate = (diagnostic == "checked nominal formal release has no proved owning caller"
                              and build.stderr.strip() == f"wosy: {diagnostic}")
            ok = (build.returncode == 1 and ("B0003" in build.stderr or ownership_gate)
                  and diagnostic in build.stderr
                  and "unexpected artifact builder invocation" not in build.stderr
                  and not any(p.is_file() for p in (project / ".wosy/artifacts").rglob("*")))
            for line_number, line in enumerate(source.splitlines(), 1):
                if "# conflict" in line:
                    column = line.index("&") + 1
                    ok = (ok and build.stderr.count("error[") == 1
                          and f"src/main.w:{line_number}:{column}" in build.stderr)
        else:
            ok = build.returncode == 0
            if ok:
                run = subprocess.run([cli, "run", target], cwd=project, text=True, capture_output=True)
                if run.returncode:
                    print(run.stdout, run.stderr, file=sys.stderr)
                    ok = False
        print(f"{'PASS' if ok else 'FAIL'} {target}: {name}", flush=True)
        if not ok:
            print(f"build exit {build.returncode}\n{build.stdout}{build.stderr}", file=sys.stderr)
        return ok


if __name__ == "__main__":
    cli = str(Path(sys.argv[1]).resolve())
    cases = [(name, body, (a, b)) for name, (body, a, b) in VALID.items()]
    cases.extend((name, body, None) for name, body in INVALID.items())
    cases.append(("guarded nominal borrowed across a non-owning call then updated", """
        Cell available =? { .value = 7; };
        if (&available == null) { 0 } else {
            Cell moved = available;
            u8 observed = observe_cell(&moved);
            moved.value = 12;
            observed + moved.value
        }
    """, (19, 19), """
        u8(*Cell) observe_cell = fn(item) { (*item).value };
    """))
    cases.extend([
        ("callee moves intact field through exclusive aggregate loan", """
            Holder item = { .cell = { .value = 2; }; .other = 5; };
            take_cell(&!item)
        """, (2, 2), TAKE_CELL),
        ("callee moves the same field twice through exclusive aggregate loan", """
            Holder item = { .cell = { .value = 2; }; .other = 5; };
            Cell saved = item.cell;
            saved.value + take_cell(&!item)
        """, None, TAKE_CELL),
    ])
    # Distinguish both branch results: running only the true branch cannot
    # establish that a copied callback keeps its original selection.
    cases.append(("copied scalar callable keeps selection after reassignment", """
        u8(u8) chosen = plus_one;
        if (flag) { chosen = plus_three; };
        u8(u8) saved = chosen;
        chosen = plus_one;
        saved(4) + chosen(1)
    """, (9, 7), """
        u8(u8) plus_one = fn(x) { x + 1 };
        u8(u8) plus_three = fn(x) { x + 3 };
    """))
    cases.extend([
        ("copied callback replaces another scalar selection", """
            u8(u8) source = plus_one;
            u8(u8) recipient = plus_three;
            if (flag) { source = plus_three; };
            recipient = source;
            source = plus_one;
            recipient(5) + source(1)
        """, (10, 8), """
            u8(u8) plus_one = fn(x) { x + 1 };
            u8(u8) plus_three = fn(x) { x + 3 };
        """),
        ("pass restored struct and the previously selected cell by value", """
            Holder item = { .cell = { .value = 2; }; .other = 5; };
            Cell saved = item.cell;
            if (flag) { item.cell = { .value = 7; }; }
            else { item.cell = { .value = 11; }; };
            total(item, saved)
        """, (14, 18), """
            u8(Holder, Cell) total = fn(item, saved) {
                Cell current = item.cell;
                saved.value + current.value + item.other
            };
        """),
    ])
    cases.append(("read old and restored fields through separate calls", """
        Holder item = { .cell = { .value = 2; }; .other = 5; };
        Cell saved = item.cell;
        if (flag) { item.cell = { .value = 7; }; }
        else { item.cell = { .value = 11; }; };
        u8 before = peek(&saved);
        u8 after = peek(&item.cell);
        Holder transferred = item;
        before + after + transferred.other
    """, (14, 18), """
        u8(*Cell) peek = fn(cell) { (*cell).value };
    """))
    cases.extend(sibling_field_cases())
    cases.extend([
        ("recursive branch repairs a partially moved record before transfer", """
            Holder input = { .cell = { .value = 3; }; .other = 9; };
            u8 count = 1;
            if (flag) { count = 3; };
            Holder result = revise(count, input);
            Cell selected = result.cell;
            selected.value + result.other
        """, (15, 13), """
            Holder(u8, Holder) revise = fn(count, item) {
                if (count == 0) {
                    item
                } else {
                    Cell taken = item.cell;
                    *u8 sibling = &item.other;
                    u8 before = *sibling;
                    item.cell = { .value = taken.value + 1; };
                    if (before != 9) { core.system_panic(); };
                    revise(count - 1, item)
                }
            };
        """),
        ("loan to a caller-local value survives a recursive callee", """
            u8 depth = 1;
            if (flag) { depth = 3; };
            accumulate(depth)
        """, (19, 5), """
            u8(u8) accumulate = fn(depth) {
                if (depth == 0) {
                    1
                } else {
                    Cell local = { .value = depth; };
                    *u8 observer = &local.value;
                    u8 deeper = accumulate(depth - 1);
                    u8 previous = *observer;
                    local.value = depth + 2;
                    deeper + previous + local.value
                }
            };
        """),
    ])
    cases.extend([
        ("joined sibling loan is consumed by a read-only call", """
            Pair pair = { .left = 2; .right = 3; };
            *u8 active = null;
            if (flag) { active = &pair.left; } else { active = &pair.right; };
            u8 selected = amount(active);
            pair.left = 7;
            pair.right = 11;
            selected + pair.left + pair.right
        """, (20, 21), """
            u8(*u8) amount = fn(reader) { *reader };
        """),
        ("both branch assignments kill a loan before a read-only call", """
            u8 prior = 3;
            u8 left = 5;
            u8 right = 9;
            *u8 active = &prior;
            if (flag) { active = &left; } else { active = &right; };
            prior = 11;
            amount(active) + prior
        """, (16, 20), """
            u8(*u8) amount = fn(reader) { *reader };
        """),
        ("disjoint sibling loans can be passed together", """
            Pair pair = { .left = 2; .right = 3; };
            *u8 reader = &pair.left;
            *!u8 writer = &!pair.right;
            u8 first = update(reader, writer);
            first + *reader
        """, (11, 11), """
            u8(*u8, *!u8) update = fn(reader, writer) {
                *writer = 7;
                *reader + *writer
            };
        """),
    ])
    cases.extend([
        ("shared and exclusive loans of distinct constant array places", """
            u8[2] slots = [2, 3];
            *u8 reader = &slots[0];
            *!u8 writer = &!slots[1];
            *writer = 7;
            *reader + *writer
        """, (9, 9)),
        ("repair a partial move within a callee before returning its owner", """
            Holder item = { .cell = { .value = 2; }; .other = 5; };
            Holder revised = change(flag, item);
            Cell selected = revised.cell;
            selected.value + revised.other
        """, (12, 16), """
            Holder(bool, Holder) change = fn(flag, item) {
                Cell old = item.cell;
                if (flag) { item.cell = { .value = 7; }; }
                else { item.cell = { .value = 11; }; };
                old.value;
                item
            };
        """),
        ("move an ordinary record through recursive arguments and results", """
            Cell input = { .value = 3; };
            u8 count = 2;
            if (flag) { count = 4; };
            Cell result = add_steps(count, input);
            result.value
        """, (7, 5), """
            Cell(u8, Cell) add_steps = fn(count, item) {
                if (count == 0) { item } else {
                    item.value = item.value + 1;
                    add_steps(count - 1, item)
                }
            };
        """),
        ("callee returns the selected non-Copy record by value", """
            Cell left = { .value = 3; };
            Cell right = { .value = 9; };
            Cell selected = choose(flag, left, right);
            selected.value
        """, (3, 9), """
            Cell(bool, Cell, Cell) choose = fn(flag, left, right) {
                if (flag) { left } else { right }
            };
        """),
        ("editing a by-value Copy record leaves the caller unchanged", """
            Point original = { .value = 3; };
            Point result = update(flag, original);
            original.value + result.value
        """, (12, 6), """
            Point(bool, Point) update = fn(flag, p) {
                if (flag) { p.value = 9; };
                p
            };
        """),
    ])
    pair_declaration = """
        (Cell, Cell)(Cell, Cell) relay_pair = fn(first, second) {
            first, second
        };
    """
    pair_args = """
        Cell first = { .value = 3; };
        Cell second = { .value = 9; };
    """
    cases.extend([
        ("whole move of a present fallibly allocated record", """
            Cell available =? { .value = 7; };
            if (&available == null) { 0 } else {
                if (flag) { Cell moved = available; moved.value }
                else { available.value }
            }
        """, (7, 7)),
        ("whole move preserves nested inline record fields", """
            Crate available =? { .point = { .value = 7; }; .other = 4; };
            if (&available == null) { 0 } else {
                if (flag) { Crate moved = available; moved.point.value + moved.other }
                else { available.point.value + available.other }
            }
        """, (11, 11), "struct Crate { Point point; u8 other; }"),
        ("receive both move-only results in order", pair_args + """
            Cell left, Cell right = relay_pair(first, second);
            left.value + 2 * right.value
        """, (21, 21), pair_declaration),
        ("discard the trailing move-only result", pair_args + """
            Cell left = relay_pair(first, second);
            left.value
        """, (3, 3), pair_declaration),
        ("callee cannot return one move-only record twice even if caller discards the second", """
            Cell item = { .value = 4; };
            Cell retained = duplicate(item);
            retained.value
        """, None, """
            (Cell, Cell)(Cell) duplicate = fn(item) {
                item, item
            };
        """),
        ("discarding a transferred result does not restore the source", pair_args + """
            Cell left = relay_pair(first, second);
            second.value + left.value
        """, None, pair_declaration),
    ])
    cases.append(("present original nominal directly borrowed by a scalar observer", """
        Cell available =? { .value = 7; };
        if (&available == null) { 0 } else {
            u8 observed = observe_cell(&available);
            available.value = 12;
            observed + available.value
        }
    """, (19, 19), """
        u8(*Cell) observe_cell = fn(item) { (*item).value };
    """))
    guarded_observer = "u8(*Cell) observe_cell = fn(item) { (*item).value };"
    cases.extend([
        ("ordinary observing call leaves another whole shared loan live", """
            Cell available =? { .value = 7; };
            if (&available == null) { 0 } else {
                *Cell still_live = &available;
                u8 observed = observe_cell(&available);
                core.free(&available);
                observed + (*still_live).value
            }
        """, None, guarded_observer),
        ("direct observing call cannot use a moved guarded original", """
            Cell available =? { .value = 7; };
            if (&available == null) { 0 } else {
                Cell moved = available;
                u8 before = moved.value;
                before + observe_cell(&available)
            }
        """, None, guarded_observer),
    ])
    guarded_editor = """
        u8(*!Cell) edit_guarded_cell = fn(item) {
            (*item).value = 13;
            (*item).value
        };
    """
    cases.extend([
        ("exclusive call loan edits the known present original backing", """
            Cell available =? { .value = 7; };
            if (&available == null) { 0 } else {
                u8 observed = edit_guarded_cell(&!available);
                observed + available.value
            }
        """, (26, 26), guarded_editor),
        ("live shared peer prevents a guarded exclusive call loan", """
            Cell available =? { .value = 7; };
            if (&available == null) { 0 } else {
                *Cell peer = &available;
                u8 observed = edit_guarded_cell(&!available);
                observed + (*peer).value
            }
        """, None, guarded_editor),
        ("direct exclusive call loan must prove guarded original exists", """
            Cell available =? { .value = 7; };
            edit_guarded_cell(&!available)
        """, None, guarded_editor, "fallible allocation is not known to be available"),
    ])
    read_owned_cell = "u8(Cell) read_owned_cell = fn(item) { item.value };"
    cases.extend([
        ("ordinary caller and guarded owner use one exact owning terminal", """
            Cell plain = { .value = 5; };
            u8 from_plain = read_owned_cell(plain);
            Cell guarded =? { .value = 7; };
            if (&guarded == null) { 0 } else { from_plain + read_owned_cell(guarded) }
        """, (12, 12), read_owned_cell),
        ("owned argument preserves guarded backing through automatic callee retirement", """
            Cell first =? { .value = 7; };
            if (&first == null) { 0 } else { read_owned_cell(first) }
        """, (7, 7), read_owned_cell),
        ("callee consumes guarded backing only on the selected branch", """
            Cell first =? { .value = 7; };
            if (&first == null) { 0 } else {
                if (flag) { read_owned_cell(first) } else {
                    u8 result = first.value + 2;
                    core.free(&first);
                    result
                }
            }
        """, (7, 9), read_owned_cell),
        ("ordinary owning call leaves the old guarded owner moved", """
            Cell first =? { .value = 7; };
            if (&first == null) { 0 } else {
                u8 observed = read_owned_cell(first);
                observed + first.value
            }
        """, None, read_owned_cell),
        ("ordinary owning call cannot consume through a live guarded peer loan", """
            Cell first =? { .value = 7; };
            if (&first == null) { 0 } else {
                *Cell peer = &first;
                u8 observed = read_owned_cell(first);
                observed + (*peer).value
            }
        """, None, read_owned_cell),
    ])
    dispose_owned_cell = """
        u8(Cell) dispose_owned_cell = fn(item) {
            u8 value = item.value;
            core.free(&item);
            value
        };
    """
    cases.extend([
        ("selected callee explicitly releases the original guarded backing", """
            Cell guarded =? { .value = 7; };
            if (&guarded == null) { 0 } else { dispose_owned_cell(guarded) }
        """, (7, 7), dispose_owned_cell),
        ("plain caller cannot release unowned nominal storage through a callee", """
            Cell plain = { .value = 5; };
            dispose_owned_cell(plain)
        """, None, dispose_owned_cell, "checked nominal formal release has no proved owning caller"),
        ("selected callee releases the owner in either branch exactly once", """
            Cell guarded =? { .value = 7; };
            if (&guarded == null) { 0 } else { dispose_by_branch(guarded, flag) }
        """, (7, 7), """
            u8(Cell, bool) dispose_by_branch = fn(item, choice) {
                u8 answer = item.value;
                if (choice) { core.free(&item); } else { core.free(&item); };
                answer
            };
        """),
    ])
    cases.append(("explicit retirement on one path and automatic retirement on the other", """
        Cell guarded =? { .value = 7; };
        if (&guarded == null) { 0 } else { close_maybe(guarded, flag) }
    """, (7, 9), """
        u8(Cell, bool) close_maybe = fn(item, choice) {
            u8 value = item.value;
            if (choice) {
                core.free(&item);
                value
            } else {
                item.value + 2
            }
        };
    """))
    formal_release_calls = """
        Cell guarded =? { .value = 7; };
        if (&guarded == null) { 0 } else { dispose(guarded) }
    """
    cases.extend([
        ("reading a field of a formally retired owner is invalid", formal_release_calls, None, """
            u8(Cell) dispose = fn(item) {
                core.free(&item);
                item.value
            };
        """, "read or move of unavailable place"),
        ("formal owner retirement cannot invalidate a live reader", formal_release_calls, None, """
            u8(Cell) dispose = fn(item) {
                *u8 reader = &item.value;
                core.free(&item);
                *reader
            };
        """),
    ])
    update_owned_cell = """
        Cell(Cell) update_owned_cell = fn(item) {
            item.value = item.value + 6;
            item
        };
    """
    cases.extend([
        ("effectful same-owner call executes for both guarded and plain values", """
            Cell plain = { .value = 7; };
            Cell plain_result = update_owned_cell(plain);
            Cell guarded =? { .value = 7; };
            if (&guarded == null) { 0 } else {
                Cell guarded_result = update_owned_cell(guarded);
                u8 result = guarded_result.value + plain_result.value;
                core.free(&guarded_result);
                result
            }
        """, (26, 26), update_owned_cell),
        ("the effectful same-owner call still consumes the old guarded binding", """
            Cell guarded =? { .value = 7; };
            if (&guarded == null) { 0 } else {
                Cell result = update_owned_cell(guarded);
                result.value + guarded.value
            }
        """, None, update_owned_cell),
    ])
    identity_cell = "Cell(Cell) relay_cell = fn(value) { value };"
    cases.extend([
        ("known guarded nominal owner moves through a same-owner relay", """
            Cell available =? { .value = 7; };
            if (&available == null) { 0 } else {
                Cell moved = relay_cell(available);
                Cell moved_again = relay_cell(moved);
                u8 value = moved_again.value;
                core.free(&moved_again);
                value
            }
        """, (7, 7), identity_cell),
        ("old guarded nominal owner remains moved across a same-owner relay", """
            Cell available =? { .value = 7; };
            if (&available == null) { 0 } else {
                Cell moved = relay_cell(available);
                moved.value + available.value
            }
        """, None, identity_cell),
        ("a live whole peer loan prevents a same-owner relay", """
            Cell available =? { .value = 7; };
            if (&available == null) { 0 } else {
                *Cell peer = &available;
                Cell moved = relay_cell(available);
                moved.value + (*peer).value
            }
        """, None, identity_cell),
        ("a guarded nominal still requires presence before a same-owner relay", """
            flag;
            Cell available =? { .value = 7; };
            Cell moved = relay_cell(available);
            moved.value
        """, None, identity_cell, "fallible allocation is not known to be available"),
    ])
    results = [check(cli, target, *case) for target in ("host", "wasi") for case in cases]
    retirement = (PROJECT.parents[1] / "conditional-owner-retirement.w").read_text()
    results.extend(check_source(cli, target, "shared owner retires exactly once in the selected arm", retirement)
                   for target in ("host", "wasi"))
    # Reading through a named whole loan must not itself establish that
    # the original fallible allocation exists. Require the Build diagnostic
    # and stop before either artifact builder is called.
    missing_presence = """%%start
struct Cell { u8 value; }
u8(bool) inspect = fn(flag) {
    flag;
    Cell available =? { .value = 7; };
    *Cell reader = &available;
    (*reader).value
};
inspect(true);
%%end
"""
    results.extend(check_source(cli, target, "whole named nominal loan needs a present edge",
                                missing_presence, reject=True,
                                diagnostic="fallible allocation is not known to be available")
                   for target in ("host", "wasi"))
    missing_argument_presence = missing_presence.replace(
        "u8(bool) inspect", "u8(*Cell) observe_cell = fn(item) { (*item).value };\nu8(bool) inspect"
    ).replace("    *Cell reader = &available;\n    (*reader).value", "    observe_cell(&available)")
    results.extend(check_source(cli, target, "direct guarded nominal call loan needs a present edge",
                                missing_argument_presence, reject=True,
                                diagnostic="fallible allocation is not known to be available")
                   for target in ("host", "wasi"))
    owner_companions = """
Cell(u8, Cell, u8) adjust = fn(before, item, after) {
    item.value = item.value + before + after;
    item
};
"""
    for target in ("host", "wasi"):
        results.append(check(cli, target, "nominal return preserves the original owner with scalar companions", """
            u8 before = 4;
            Cell original =? { .value = 7; };
            if (&original == null) { 0 } else {
                Cell returned = adjust(before, original, 2);
                u8 answer = returned.value;
                core.free(&returned);
                answer
            }
        """, (13, 13), owner_companions))
    run_companion_calls = "%%start\n" + TYPES + """
u8 calls = 0;
u8() observe = fn() {
    calls = calls + 1;
    4
};
Cell(Cell, u8) keep = fn(item, argument) {
    argument;
    item
};
Cell(u8, Cell, u8) change = fn(left, item, right) {
    item.value = item.value + left + right;
    item
};
u8() identity = fn() {
    Cell first =? { .value = 7; };
    if (&first == null) { 0 } else {
        Cell result = keep(first, observe());
        u8 answer = result.value;
        core.free(&result);
        answer
    }
};
u8() edit = fn() {
    Cell first =? { .value = 7; };
    if (&first == null) { 0 } else {
        Cell result = change(observe(), first, 1 + 2);
        u8 answer = result.value;
        core.free(&result);
        answer
    }
};
if (identity() != 7 || calls != 1) { core.system_panic(); };
if (edit() != 14 || calls != 2) { core.system_panic(); };
%%end
"""
    results.extend(check_source(cli, target,
        "scalar companion calls execute exactly once even when a pure owner relay is erased",
        run_companion_calls) for target in ("host", "wasi"))
    pair_function = """
u8(Cell, Cell) consume_pair = fn(a, b) {
    a.value + b.value
};
"""
    pair_inputs = """
Cell first =? { .value = 7; };
if (&first == null) { 0 } else {
    Cell second =? { .value = 9; };
    if (&second == null) { 0 } else {
        REPLACE
    }
}
"""
    distinct_pair = pair_inputs.replace("REPLACE", "consume_pair(first, second)")
    mixed_pair = pair_inputs.replace("REPLACE", """
        Cell plain = { .value = 3; };
        if (flag) { consume_pair(first, plain) } else { consume_pair(plain, second) }
    """)
    pair_program = "\n".join(("%%start", TYPES, pair_function,
        f"u8() different = fn() {{ {distinct_pair} }};",
        f"u8(bool) mixed = fn(flag) {{ {mixed_pair} }};",
        "if (different() != 16 || mixed(true) != 10 || mixed(false) != 12) { core.system_panic(); };",
        "%%end"))
    for target in ("host", "wasi"):
        results.append(check_source(cli, target,
            "two guarded nominal parameters and their exact inline alternatives", pair_program))
        results.append(check(cli, target, "two owned arguments must not move the same guarded binding",
            pair_inputs.replace("REPLACE", "consume_pair(first, first)"), None, pair_function))
    imported_owner_main = """%%start
model = namespace checked_access_release "src/model.w";
u8() inspect = fn() {
    model.Cell plain = { .value = 7; };
    model.Cell plain_result = model.change(plain);
    model.Cell guarded =? { .value = 7; };
    if (&guarded == null) { 0 } else {
        model.Cell changed = model.change(guarded);
        u8 sum = changed.value + plain_result.value;
        core.free(&changed);
        sum
    }
};
u8() clean = fn() {
    model.Cell guarded =? { .value = 17; };
    if (&guarded == null) { 0 } else { model.finish(guarded) }
};
if (inspect() != 26 || clean() != 17) { core.system_panic(); };
%%end
"""
    imported_owner_model = """%%start
struct Cell { u8 value; }
Cell(Cell) change = fn(item) {
    item.value = item.value + 6;
    item
};
u8(Cell) finish = fn(item) {
    u8 answer = item.value;
    core.free(&item);
    answer
};
%%end
"""
    results.extend(check_source(cli, target, "imported nominal moves and explicit retirement",
                                imported_owner_main, modules={"model.w": imported_owner_model})
                   for target in ("host", "wasi"))
    for target in ("host", "wasi"):
        for name, tail, expected in (
            ("borrow a guarded nested linear record", "*Holder read = &h; (*read).other", 6),
            ("move a guarded nested linear record", "Holder moved = h; moved.cell.value + moved.other", 9),
        ):
            source = """
Holder h =? { .cell = { .value = 3; }; .other = 6; };
if (&h == null) { 0 } else { TAIL }
""".replace("TAIL", tail)
            results.append(check(cli, target, name, source, (expected, expected)))
    composed_nominal = """
Cell(Cell) keep_owner = fn(item) { item };
Cell(u8, Cell) adjust_owner = fn(amount, item) {
    item.value = item.value + amount;
    item
};
"""
    for target in ("host", "wasi"):
        for name, expression, expected in (
            ("nested nominal calls thread the same guarded owner", "adjust_owner(2, adjust_owner(1, h))", (10, 10)),
            ("mutually exclusive nominal calls thread the same guarded owner", "if (flag) { adjust_owner(1, h) } else { adjust_owner(2, h) }", (8, 9)),
            ("guarded branch computes a local scalar before its selected transfer",
                "if (flag) { u8 amount = 3; adjust_owner(amount, h) } else { u8 amount = 4; adjust_owner(amount, h) }", (10, 11)),
            ("nested and selected nominal calls compose", "keep_owner(if (flag) { adjust_owner(1, h) } else { adjust_owner(2, h) })", (8, 9)),
            ("a conditional arm can transfer its named owner directly", "if (flag) { h } else { adjust_owner(2, h) }", (7, 9)),
        ):
            source = """
Cell h =? { .value = 7; };
if (&h == null) { 0 } else {
    Cell returned = PIPELINE;
    u8 result = returned.value;
    core.free(&returned);
    result
}
""".replace("PIPELINE", expression)
            results.append(check(cli, target, name, source, expected, composed_nominal))
        branched_read = """
Cell h =? { .value = 7; };
if (&h == null) { 0 } else {
    Cell returned = if (flag) { keep_owner(h) } else { h };
    returned.value + h.value
}
"""
        results.append(check(cli, target, "both arms consume the original guarded owner",
                             branched_read, None, composed_nominal))
    for target in ("host", "wasi"):
        for label, arms in (
            ("select a guarded owner from distinct allocations", "if (flag) { left } else { right }"),
            ("select a guarded owner through alternate relays", "if (flag) { keep_owner(left) } else { keep_owner(right) }"),
        ):
            body = """
Cell left =? { .value = 4; };
if (&left == null) { 0 } else {
    Cell right =? { .value = 9; };
    if (&right == null) { 0 } else {
        Cell selected = ARMS;
        u8 answer = selected.value;
        core.free(&selected);
        answer
    }
}
""".replace("ARMS", arms)
            results.append(check(cli, target, label, body, (4, 9), composed_nominal))
    for target in ("host", "wasi"):
        for name, body, result, definitions in (
            ("guarded fixed u8 array is usable after its presence check",
             "u8[3] values =? [7, 8, 9]; if (&values == null) { 0 } else { values[0] + values[2] }", (16, 16), ""),
            ("guarded fixed Bool array preserves typed literal values",
             "bool[2] values =? [true, false]; if (&values == null) { 0 } else { if (values[0] && !values[1]) { 17 } else { 0 } }",
             (17, 17), ""),
            ("guarded allocation moves an existing nominal field",
             "Cell item = { .value = 14; }; Holder holder =? { .cell = item; .other = 4; }; if (&holder == null) { 0 } else { holder.cell.value + holder.other }",
             (18, 18), ""),
            ("guarded nested construction moves an existing nominal leaf",
             "Cell item = { .value = 14; }; Packet packet =? { .holder = { .cell = item; .other = 4; }; }; if (&packet == null) { 0 } else { packet.holder.cell.value }",
             (14, 14), "struct Packet { Holder holder; }"),
        ):
            results.append(check(cli, target, name, body, result, definitions))
        for name, body in (
            ("guarded move consumes its original field on the success path",
             "Cell item = { .value = 14; }; Holder holder =? { .cell = item; .other = 4; }; if (&holder == null) { 0 } else { holder.other + item.value }"),
            ("guarded move cannot invalidate a live reader of a field",
             "Cell item = { .value = 14; }; *Cell read = &item; Holder holder =? { .cell = item; .other = 4; }; if (&holder == null) { 0 } else { holder.other + (*read).value }"),
        ):
            results.append(check(cli, target, name, body, None))
    guarded_inline_followup = [
        ("observing only the nullable address of a guarded scalar needs no presence test",
         "u8 unused =? 4; &unused; 17", (17, 17), ""),
        ("guarded moved field storage cleans up if only its address is observed",
         "Cell item = { .value = 9; }; Holder unused =? { .cell = item; .other = 4; }; &unused; 17", (17, 17), ""),
        ("guarded Bool scalar after explicit presence",
         "bool x =? true; if (&x == null) { 0 } else { if (x) { 17 } else { 0 } }", (17, 17), ""),
        ("guarded scalar lexical computation",
         "u8 a = 4; u8 b = 9; u8 x =? a + b; if (&x == null) { 0 } else { x }", (13, 13), ""),
        ("guarded allocation moves a whole existing nominal record",
         "Cell item = { .value = 17; }; Cell owner =? item; if (&owner == null) { 0 } else { owner.value }", (17, 17), ""),
        ("guarded allocation moves elements of a fixed linear array",
         "Cell first = { .value = 3; }; Cell second = { .value = 9; }; Cell[2] cells =? [first, second]; if (&cells == null) { 0 } else { cells[0].value + cells[1].value }",
         (12, 12), ""),
        ("guarded fixed copyable array can be copied after presence",
         "u8[2] values =? [4, 9]; if (&values == null) { 0 } else { u8[2] copy_values = values; values[0] + copy_values[1] }",
         (13, 13), ""),
    ]
    for target in ("host", "wasi"):
        for item in guarded_inline_followup:
            results.append(check(cli, target, *item))
    print(f"{sum(results)}/{len(results)} passed")
    sys.exit(0 if all(results) else 1)
