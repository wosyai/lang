"""Run against an isolated Dev3 canonical snapshot emitter and Dev6 graph consumer.
No edits to a working Dev3 checkout; separate processes for every warm/cold invocation.
Args: pinned snapshot emitter, pinned provider, independent incumbent CLI, Dev6 fixture executable.
"""
import json
import sys
from pathlib import Path
import tempfile
import subprocess
sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from installed_main_flow_check import fixture, check, leaf_text

EMITTER, PROVIDER, INCUMBENT, CONSUMER = map(lambda x:str(Path(x).resolve()), sys.argv[1:])
def snapshot(root,profile):
    return subprocess.run([EMITTER, 'dev6-test-snapshot', 'app', profile], cwd=root, check=True, capture_output=True).stdout
def run(root, storage, profile):
    snap=snapshot(root,profile)
    answer = subprocess.run([CONSUMER, PROVIDER, str(storage)], input=snap, check=True, capture_output=True)
    return json.loads(answer.stdout), json.loads(snap)[0]
def case(folder, profile, proof):
    root, db, cold = folder/'project', folder/'db', folder/'cold'
    leaf = fixture(root, "true", transitive=not proof, callable_check=not proof,single=proof)
    if proof:
        src = '%%start\ni16(i16) same = fn(v) { v };\ni16 result = same(7);\nproof unchanged for same(entry) -> (out) ensures (out == core.old(entry)) {}\n%%end\n'
        leaf.write_text(src)
    original=leaf.read_bytes()
    assert check(INCUMBENT,root,profile)==(0,b'',b'')
    if not proof:
        # A source packet from a different revision must not be treated as
        # an ordinary recomputation or written into the store.
        mixed=json.loads(snapshot(root,profile))
        mixed[1][-1] += '\n'
        stale=subprocess.run([CONSUMER,PROVIDER,str(folder/'mixed')],
            input=json.dumps(mixed).encode(),capture_output=True)
        assert stale.returncode!=0 and b'source bytes differ' in stale.stderr,stale
        assert not (folder/'mixed').exists()
    first, graph=run(root,db,profile)
    assert len(graph['nodes'])==(1 if proof else 3)
    second, _=run(root,db,profile)
    # Only the provider can attest that it consumed the stored continuation.
    hits=(first['offered'],first['consumed'],second['offered'],second['consumed'])
    assert hits==(False,False,True,True),(first,second)
    assert first['report']==second['report']==[],first
    if proof: leaf.write_text(src.replace('out ==','out !='))
    else: leaf.write_text(leaf_text("false",True))
    oracle=check(INCUMBENT,root,profile)
    changed, after=run(root,db,profile)
    independent,_=run(root,cold,profile)
    assert changed==independent and not changed['offered'] and not changed['consumed'],(changed,independent)
    assert [n['id'] for n,m in zip(graph['nodes'],after['nodes']) if n['content_revision']!=m['content_revision']]==[0 if proof else 2]
    report=changed['report']
    if proof:
        assert oracle[0]==1 and b'proof obligation failed' in oracle[2],oracle
        assert any('proof obligation failed' in d.get('Diagnostic',{}).get('message','') for d in report), report
    else:
        assert oracle==(19,b'changed',b''),oracle
        effects=[d['Effects']['deferred'] for d in report if 'Effects' in d]
        assert len(effects)==1 and bytes(effects[0]['stdout'])==oracle[1] and bytes(effects[0]['stderr'])==oracle[2],effects
    refuted_again,_=run(root,db,profile)
    assert refuted_again == dict(changed, offered=True, consumed=True), refuted_again
    # Reverting the leaf must not resurrect an old stored checkpoint. A
    # target/profile owns its current state only, not an archive of builds.
    leaf.write_bytes(original)
    reverted,_=run(root,db,profile)
    assert reverted==first,(reverted,first)
    print(profile, 'named proof: stored, resumed, invalidated, cold parity' if proof else 'main->middle->leaf: stored, resumed, invalidated, cold parity')
for profile in ('dev','wasm'):
    for proof in (False,True):
        with tempfile.TemporaryDirectory(prefix="wosy-canonical-cut-") as work:
            case(Path(work),profile,proof)
