"""Print structural event witnesses for six fixtures. Does not authorize a reborrow."""
import json
from pathlib import Path
import subprocess
import sys

here = Path(__file__).resolve().parent
observer = Path(sys.argv[1]).resolve()


def events(source, cfg):
    pts = {p["id"]: p for p in cfg["points"]}
    read_at = source.index("&!(*view)") + len("&!(*")
    [read] = [p for p in pts.values() if "Read" in p["kind"] and
              p["source_span"]["range"]["start"] == read_at]
    holder = read["kind"]["Read"]["binding"]
    output = []

    def walk(idx, prefix):
        assert idx not in prefix, "these fixture prefixes are acyclic"
        path = [*prefix, idx]
        if idx != read["id"]:
            for nxt in pts[idx]["successors"]:
                walk(nxt, path)
            return
        seq = [pts[i] for i in path]
        active = []
        installs = []
        for pos, p in enumerate(seq):
            k = p["kind"]
            if k == "ScopeEnter":
                active.append(p["scope"])
            elif k == "ScopeExit":
                assert active.pop() == p["scope"]
            elif isinstance(k, dict):
                bind = k.get("Bind", {}).get("binding")
                assign = k.get("Assign", {})
                if not (bind == holder or assign.get("target", {}).get("binding") == holder):
                    continue
                # All inputs here initialize the named holder immediately after
                # the borrow. Assign also carries the exact RHS occurrence.
                issuance = seq[pos - 1]
                assert assign.get("rhs_point", issuance["id"]) == issuance["id"]
                assert issuance["successors"] == [p["id"]]
                borrow = issuance["kind"]["Borrow"]
                [origin] = [i for i, fact in enumerate(cfg["facts"])
                            if fact.get("Fresh", {}).get("loan") == borrow["loan"]]
                owner = borrow["place"]["binding"]
                assert holder != owner and borrow["loan"]["origin_place"] == borrow["place"]
                [decl] = [q for q in seq[:pos-1] if isinstance(q["kind"], dict) and
                          q["kind"].get("Bind", {}).get("binding") == owner]
                assert decl["scope"] in active
                installs.append((origin, decl["scope"], issuance["id"], p["id"]))
        origin, scope, _, _ = installs[-1]
        output.append((origin, scope in active))
        print(" path", path, "installs (origin, owner scope, borrow, install)",
              installs, "open scope ids", active, "read", idx)

    [entry] = [p["id"] for p in pts.values() if p["kind"] == "Entry"]
    walk(entry, [])
    return sorted(output)


for arch in ("native", "wasm"):
    for owner in ("scalar", "array"):
        for variant in ("neutral", "alternate", "expired"):
            p = here.parent / f"{owner}-{variant}.w"
            capture = json.loads(subprocess.check_output([observer, p, arch]))
            print(arch, owner, variant)
            observed = events(p.read_text(), capture["cfg"])
            expected = {"neutral": [(0, True)] * 3,
                        "alternate": [(0, True), (1, True)],
                        "expired": [(0, True), (1, False)]}
            assert observed == expected[variant], observed
