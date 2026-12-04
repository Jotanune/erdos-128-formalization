"""Transfer exact physical recipes to individual density intervals and test an exhaustive partition."""
import os
for key in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","MKL_NUM_THREADS"):os.environ[key]="3"
from c4_step import cm,fc
from fractions import Fraction as F
import slabs,math,sys,time,json
import numpy as np
from pathlib import Path
from functools import lru_cache
import cubic
ROOT=cm.OUT
P=Path(__file__).resolve().parent
def read(p):return json.loads(p.read_bytes())
def put(path,data):path.write_text(json.dumps(data,default=str,indent=1),"utf8")
@lru_cache(None)
def imported():
    row=slabs.oldfetch_c4()
    for path in sorted(ROOT.glob("c4*_dual.json")):row.extend(read(path))
    return row
@lru_cache(None)
def extra_names():
    result={r["family"] for r in imported() if r["family"].startswith(("LG_","RHOSOS_","FCUB_","CUB_","BAL_","ARMS_","RATES_"))}
    return sorted(result)
def regenerate(key,b,l,h):
    if key.startswith("LG_"):
        _,n,t,ti,label,ws=key.split("_")
        return cm.localrow((int(n),int(t),int(ti),label),tuple(map(int,ws.split(","))),l,h)
    if key.startswith("RHOSOS_"):
        _,kind,z=key.split("_");return cm.matchrow(F(z),l,h,kind)
    if key.startswith("FCUB_"):return fc.row(key,b,l,h)
    if key.startswith("CUB_"):
        _,idx,ell,a,k,j,sg=key.split("_")
        if cubic.coefs(b,F(ell),int(a),int(k),F(j),l/2,h/2) is None:raise ValueError("inadmissible curvature")
        return cubic.regenerate_cub(key,b,l/2,h/2)
    if key.startswith("BAL_"):return cm.balanced_safe.row(key,b,l,h)
    if key.startswith("ARMS_"):return cm.arm.regenerate(key,b,h/2)
    if key.startswith("RATES_"):
        _,t,idx,ell,a,k,d,v=key.split("_");t,idx,a,k,d=map(int,(t,idx,a,k,d));v=list(map(int,v.split(",")))
        assert F(ell)>0 and abs(a)<=1 and abs(a)+abs(1+k)<=2 and 0<d<=1000 and all(abs(x)<=d for x in v)
        co=cm.bal.coeff_bal(b,F(ell),a,k,l/2,h/2) if t==5 else cm.arm.coeff(t,b,F(ell),a,k,h/2)
        if co is None:raise ValueError("inadmissible curvature")
        ar,den=cm.vector(cm.arm.tables()[t,idx],co,v,d);return key,ar,den
    raise KeyError(key)
def portfolio(tag,b,maxdepth,seconds):
    assert b>=F(3,125);slabs.oldfetch_c4=slabs.fetch;slabs.fetch=imported
    begin=time.monotonic();front=[(F(1243,5000),F(3197,10000),0)];closed=[];open_=[];hist=[]
    while front and time.monotonic()-begin<seconds:
        l,h,d=front.pop(0)
        base=slabs.catalog(b,h)
        for key in extra_names():
            try:_,a,den=regenerate(key,b,l,h)
            except ValueError:continue
            base[(key,)]=(a[:,None],(F(1),),den)
        rec={};old=slabs.store
        def putrec(name,r):rec.update(r)
        slabs.store=putrec
        try:slabs.solve(b,l,h,base)
        finally:slabs.store=old
        name=tag+"_"+str(l).replace("/","d")+"_"+str(h).replace("/","d")
        put(ROOT/(name+".json"),rec);hist.append([name,l,h,rec.get("best")])
        if "exact" in rec:closed.append([name,l,h,rec["exact"]])
        elif d==maxdepth:open_.append([name,l,h,rec.get("best")])
        else:
            m=(l+h)/2;front.extend([(l,m,d+1),(m,h,d+1)])
        put(ROOT/(tag+"_partition.json"),dict(b=b,accepted=closed,open=open_,left=front,history=hist,seconds=time.monotonic()-begin))
if __name__=="__main__":portfolio(sys.argv[1],F(sys.argv[2]),int(sys.argv[3]),int(sys.argv[4]))
