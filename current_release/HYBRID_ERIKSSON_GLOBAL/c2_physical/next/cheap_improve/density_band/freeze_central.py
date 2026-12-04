"""Replay transitive slab coverage and hashes of every code file named by the source receipts."""
import os
for v in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","MKL_NUM_THREADS"):os.environ[v]="1"
from fractions import Fraction as Q
import hashlib,json
from pathlib import Path
here=Path(__file__).parent.resolve()
digest=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
files={}
for p in sorted(here.glob("*bound_*.json")):
    cert=json.loads(p.read_text());t=Q(cert["T"]);l,h=map(Q,cert["rho"]);il,iu=map(Q,cert["cut"])
    assert Q(cert["second"]["minimum"])>0
    assert cert["first"]["margin"]=="None" or Q(cert["first"]["margin"])>0
    for name,val in cert["sha256"].items():
        src=here/name if (here/name).is_file() else here.parent/name
        assert src.is_file() and val==digest(src),(p.name,name)
    files[p.name]=(t,l,h,il,iu,digest(p))
thresholds={v[0] for v in files.values()}
bands={(v[1],v[2]) for v in files.values()}
goals=sorted((t,l,h) for t in thresholds for l,h in bands)
compiled=[]
for t,l,h in goals:
    chain=[];current=Q(0)
    while True:
        candidates=[(v[4],n) for n,v in files.items() if v[0]<=t and v[1]<=l and h<=v[2] and v[3]<=current<v[4]]
        if not candidates:break
        cap,n=max(candidates);chain.append({"receipt":n,"sha256":files[n][5]});current=cap
    assert current>0
    compiled.append(dict(T=str(t),rho=[str(l),str(h)],floor=str(current),chain=chain))
f=here/"CENTRAL_BAND_CHAINS.json";f.write_text(json.dumps(compiled,indent=2)+"\n")
for v in compiled:print(v["T"],v["rho"],v["floor"],len(v["chain"]))
print("SHA256",digest(f))

