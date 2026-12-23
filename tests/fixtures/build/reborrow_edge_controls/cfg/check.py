"""Replay the existing analyzer (not the LLVM backend or the program)."""

import json
from pathlib import Path
import subprocess
import sys

here = Path(__file__).resolve().parent
observer = Path(sys.argv[1]).resolve()
for owner in ("scalar", "array"):
    for target in ("native", "wasm"):
        for variant in ("neutral", "alternate", "expired"):
            for read_only in (False, True):
                path = (here / f"{owner}-{variant}-read.w" if read_only
                        else here.parent / f"{owner}-{variant}.w")
                text = path.read_text()
                capture = json.loads(subprocess.check_output([observer, path, target]))
                graph = capture["cfg"]
                diagnostics = capture["diagnostics"]
                if not read_only:
                    # Historical observation only. Rejection of a valid child
                    # is not a requirement for subsequent implementations.
                    print("child", target, owner, variant, diagnostics,
                          "initial points", len(graph["initial_points"]))
                    continue
                assert len(graph["points"]) == len(graph["initial_points"]) > 0
                read_at = text.index("*view;") + 1
                [p] = [p for p in graph["points"] if isinstance(p["kind"], dict)
                       and "Read" in p["kind"] and p["source_span"]["range"]["start"] == read_at]
                holder = p["kind"]["Read"]["binding"]
                names = []
                for fact in graph["facts"]:
                    loan = fact["Fresh"]["loan"]
                    place = loan["origin_place"]
                    assert loan["parent"] is None and place["binding"] != holder
                    s = place["binding"]["declaration_span"]
                    names.append(text[s["start"]:s["end"]])
                    if owner == "scalar":
                        assert place["projections"] == []
                    else:
                        [projection] = place["projections"]
                        token = projection["Index"]["Integer"]["span"]
                        assert text[token["start"]:token["end"]] == "0"
                assert names == (["scratch"] if variant == "neutral" else ["scratch", "other"])
                if variant == "expired":
                    assert [message for _, message in diagnostics].count("read or move of unavailable place") >= 1
                    assert all(code == "B0003" for code, _ in diagnostics)
                    print("rejected direct read", target, owner, p["possible_origins"], diagnostics)
                else:
                    assert not diagnostics
                    assert p["possible_origins"] == ([0, 1] if variant == "alternate" else [0])
            print(target, owner, variant, "observed")
