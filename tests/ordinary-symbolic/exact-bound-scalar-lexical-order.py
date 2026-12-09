from pathlib import Path
from itertools import product
import subprocess, sys, tempfile, json
p=Path(sys.argv[1]).resolve(strict=True)
fixture=Path(__file__).with_name("exact-local-array-cells-quota.py")
manifest=fixture.read_text().split('manifest = """',1)[1].split('"""',1)[0]
guard='{.stdout="";.stderr="BOUND-SCALAR";.code=111;.files=[{.path="y.json";.state=y;}];}'
first='{.stdout="";.stderr="EQUALITY";.code=110;.files=[];}'
count=0
for target,bad,scope,quota in product(('native','wasm-wasip1'),(False,True),
    ((),('--main-flow-only',),('--declared-package',)),((),('--max-errors','2'),('--all-errors',))):
    with tempfile.TemporaryDirectory(prefix='dev3-bound-ordinary-scalar-') as d:
        root=Path(d); (root/'src').mkdir()
        (root/'wosy.toml').write_text(manifest.format(output=target))
        op='!=' if bad else '=='
        (root/'src/main.w').write_text(f'''%%start
i8(i8) identity=fn(n){{n}};
unit(i8) verify=fn(n){{i8 y=identity(n); core.require(y==n,{first}); if(n==7){{core.require(y{op}7,{guard});}};}};
%%end
''')
        r=subprocess.run([p,'check',*scope,*quota],cwd=root,capture_output=True,timeout=20)
        rejected=bad and scope!=('--main-flow-only',)
        expected=(111,b'',b'BOUND-SCALAR') if rejected else (0,b'',b'')
        assert (r.returncode,r.stdout,r.stderr)==expected,(target,bad,scope,quota,r)
        state=root/'.wosy/outputs/check/y.json'
        assert state.is_file()==rejected
        if rejected:
            assert json.loads(state.read_text())=={"type":{"kind":"i8"},"value":7}
        assert not list(root.rglob("artifact-manifest.json"))
        count+=1
print(f'{count} scalar identity control checks preserve the unbounded lexical comparison and exact report')
