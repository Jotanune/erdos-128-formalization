"""Verify the three four-root selection templates.

python -I -S -B check_templates.py <extracted certificate archive>
Reads the historical inputs as data, without importing their modules.
"""
from pathlib import Path
from itertools import combinations as choose, combinations_with_replacement as pairs
from collections import Counter
import gzip, json, ast, hashlib, sys, re

if not __debug__:raise RuntimeError('Assertions required')
src=Path(sys.argv[1])/'CODEX_NATIVE_RESEARCH/density'
sha={}
def read(k):
    b=(src/k).read_bytes()
    sha[k]=hashlib.sha256(b).hexdigest()
    return b
keys=ast.literal_eval(re.search(rb'^keys=(\([0-9,]+\))',read('S157M/independent.py'),re.M)[1].decode())
arcs=list(choose(range(4),2))
stats={}
for name,edges in [
        ('path',[(0,3),(1,2),(2,3)]),
        ('star',[(0,3),(1,3),(2,3)]),
        ('isolated',[(1,3),(2,3)])]:
    t=keys.index(sum(2**arcs.index(e)for e in edges))
    # A vertex cannot simultaneously touch two adjacent roots.
    sig=[m for m in range(16)if all((m>>a)&(m>>b)&1==0 for a,b in edges)]
    # Only disjoint signatures can be joined.
    absent=list(pairs(sig,2))
    present=[(a,b)for a,b in absent if a&b==0]
    stats[t]=dict(name=name,edges=edges,signatures=sig,nonedge=len(absent),
                  edge=len(present),dimension=len(absent)+len(present))
assert [stats[t]['dimension']for t in (4,6,5)]==[57,67,81]
totals={}
for tag,file,actual in [
        ('lower','S172/floor_physical.json.gz',{'path':12,'star':2,'isolated':2}),
        ('upper','S173/roof_cert.json.gz',{'path':6})]:
    data=json.loads(gzip.decompress(read(file)))['regions'][0]['four']
    seen=Counter()
    for fees,item in data:
        inp=item['input']
        t=inp['t']
        rec=stats[t]
        assert inp['b']=='23/1000' and inp['c']=='4/27'
        assert inp['alpha']==('191/500' if tag=='lower' else '79/200')
        assert len(inp['mask'])==len(rec['signatures'])
        assert all(m in (0,1) for m in inp['mask'])
        for key in ('J','H'):
            A=item['fac'][key]
            assert len(A)==rec['dimension']
            assert len({len(a)for a in A})==1
        seen[rec['name']]+=1
    assert seen==actual
    totals[tag]=seen
print(json.dumps(dict(sha256=sha,templates=stats,policies=totals),sort_keys=True,indent=2))

