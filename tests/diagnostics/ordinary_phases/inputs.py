from pathlib import Path
import hashlib
import sys
here=Path(sys.argv[1])
here.mkdir(exist_ok=False)
fixtures=Path(__file__).resolve().parents[3]/"crates/wosy-compiler/tests/fixtures"
src=(fixtures/"conditional-aggregate-transfer.w").read_text()
needle="if (take) { result = accept_packet(packet); };"
assert src.count(needle)==1
sources={"deep_conditional_transfer":src.replace(needle,"if (take) { "*80+"result = accept_packet(packet);"+" };"*80)}
src=(fixtures/"structured-owner-factory.w").read_text()
needle="if (choose) { make_packet(length) } else { make_alt(length) }"
assert src.count(needle)==1
nested=needle
for i in range(1,41):
    nested=f"if (length != {i}) {{ {nested} }} else {{ make_alt(length) }}"
sources["deep_structured_owner_return"]=src.replace(needle,nested)
rhs="41"
for i in range(48):
    rhs=f"if (flag) {{ u64 level{i} = {rhs}; level{i} }} else {{ 41 }}"
sources["deep_rhs"]=f"%%start\nu64(bool) probe = fn(flag) {{ {rhs} }};\nu64 answer = probe(true);\n%%end"
for name,source in sources.items():
    data=source.encode()
    (here/(name+".w")).write_bytes(data)
    print(name,len(data),hashlib.sha256(data).hexdigest())
