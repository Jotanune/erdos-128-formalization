"""Compare the two ancillary packages to the data consumed by Lean.

python -I -S -B check_appendices.py <fixed_mass> <formal>
The former directory contains en/anc and es/anc, and the latter contains src.
This checker reads only JSON and binary data. No archived code is imported.
"""
from pathlib import Path
from collections import Counter
import json, struct, hashlib, sys

if not __debug__: raise RuntimeError('Assertions required')
article=Path(sys.argv[1])
formal=Path(sys.argv[2])/'src/data/balance/gram'
sha={}
def read(root,file):
    b=(root/file).read_bytes()
    sha[file]=hashlib.sha256(b).hexdigest()
    return b
for name in ['check_selection.py','check_partitions.py','partition-squares.json']:
    a=read(article,'en/anc/'+name)
    assert a==read(article,'es/anc/'+name)
squares=json.loads(a)
assert Counter(s['r']for s in squares)=={1:1,3:3,5:14}
assert len({(s['r'],s['key'])for s in squares})==len(squares)
verified=0
for j,s in enumerate(squares,1):
    raw=read(formal,f'block{j:02d}.bin')
    n,k,m=struct.unpack_from('<HHH',raw)
    assert len(raw)==6+m+16*n**2
    r=s['r']
    t=(7-r)//2
    assert r==(5 if j<=14 else 3 if j<=17 else 1)
    assert m==1<<(r*t+t*(t-1)//2)
    assert s['key']==k and 0<=k<1<<(r*(r-1)//2)
    assert list(raw[6:6+m])==s['tag'] and max(s['tag'])<n
    data=[-(w//2)-1 if w%2 else w//2 for w, in struct.iter_unpack('<Q',raw[6+m:])]
    assert len(s['F'])==n and all(len(x)==n and all(type(v)==int for v in x)for x in s['F'])
    assert data[n*n:]==sum(s['F'],[])
    gram=[sum(x*y for x,y in zip(u,v,strict=True))for u in s['F']for v in s['F']]
    assert data[:n*n]==gram
    verified+=len(gram)
assert verified==8609
print(json.dumps(dict(blocks=len(squares),products=verified,sha256=sha),sort_keys=True,indent=2))

