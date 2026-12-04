"""C4 reproducible fractional cubic rows. All interval arguments are edge densities (rho), not energies."""
import os
for key in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","MKL_NUM_THREADS"):os.environ[key]="1"
import itertools,math,json,sys
from fractions import Fraction as F
from pathlib import Path
from functools import lru_cache
import numpy as np
D=Path(__file__).resolve().parent
sys.path.insert(0,str(D));sys.path.insert(1,str(D.parent))
import search_quota as q
import cubic
LO=F(1243,5000);HI=F(3197,10000)
def label(h,ell,a,k,j,v,d):
    g=math.gcd(d,*v);d//=g;v=[i//g for i in v]
    return "FCUB_{}_{}_{}_{}_{}_{}_{}".format(h,ell,a,k,j,d,".".join(map(str,v)))
def parse(n):
    fam,h,e,a,k,j,d,data=n.split("_");assert fam=="FCUB";h,a,k,d=map(int,(h,a,k,d));e,j=F(e),F(j);v=tuple(map(int,data.split(".")))
    if h not in cubic.cubetables() or not (1<=d<=1000 and max(abs(i) for i in v)<=d and len(v)==cubic.tables()[5,h].shape[-1]):raise ValueError("invalid signature quotas")
    if not (abs(a)<=1 and abs(a)+abs(1+k)<=2 and e>0 and abs(j)<=F(1,3)):raise ValueError("invalid prices")
    if label(h,e,a,k,j,v,d)!=n:raise ValueError("noncanonical label")
    return h,e,a,k,j,v,d
def params(n,b,lo,hi):
    h,e,a,k,j,v,d=parse(n);b,lo,hi=map(F,(b,lo,hi));L,H=lo/2,hi/2
    if not 0<=4*b<=L<H<=F(1,4):raise ValueError("outside supported physical range")
    c=cubic.coefs(b,e,a,k,j,L,H)
    if c is None:raise ValueError("endpoint curvature must be positive")
    return h,v,d,c
def row(n,b,lo=LO,hi=HI):
    h,v,d,c=params(n,b,lo,hi)
    arr,den=q.row(5,h,c,v,d)
    return n,arr,den
def record_name(r):
    return label(r["h"],F(r["ell"]),r["a"],r["k"],F(r["j"]),r["sign"],r.get("den",100))
def seeds():
    base={}
    for path in [D/"fractional_cubic_matching.json"]+sorted(D.glob("c4_*_pricing.json")):
        if path.exists():
            for r in json.loads(path.read_bytes())["examples"]:
                n=r.get("label") or record_name(r)
                t=parse(n);base[n]=t
    for p in (D.parent.parent.parent/"c2_marked").glob("quota_*.json"):
        dat=json.loads(p.read_bytes())
        for r in dat.get("rows",[])[:32]:
            if r["t"]==5:
                for j in (F(1,3),-F(1,3)):
                    n=label(r["h"],F(r["ell"]),r["a"],r["k"],j,r["v"],r["den"])
                    base[n]=parse(n)
    return base
def bank(b,lo=LO,hi=HI):
    for n in sorted(seeds()):
        try:yield row(n,b,lo,hi)
        except ValueError:continue
def pricing(p,b,lo=LO,hi=HI,max_count=65,seed=53):
    """Deterministic warm-start + bound constrained local search. Exact columns on emission."""
    p=np.asarray(p,dtype=float);b,lo,hi=map(F,(b,lo,hi))
    if p.shape!=(410,) or not np.isfinite(p).all():raise ValueError("need finite 410-vector")
    if not 0<=4*b<=lo/2<hi/2<=F(1,4):raise ValueError("outside supported physical range")
    candidates=seeds();states={};hits={}
    for n,(h,e,a,k,j,v,d) in candidates.items():
        co=cubic.coefs(b,e,a,k,j,lo/2,hi/2)
        if co is None:continue
        if h not in states:states[h]=q.makevar(p,5,h)
        (score,vec),_,_=q.optimize(co,np.asarray(v)/d,states[h])
        if score< -1e-11:
            y=label(h,e,a,k,j,vec,100);hits[y]=min(score,hits.get(y,score))
    for n in sorted(hits,key=hits.get)[:max_count]:yield row(n,b,lo,hi)
def separate(p,b,lo=LO,hi=HI,max_count=65,seed=53):
    return pricing(p,b,lo,hi,max_count,seed)
def run(path,tag):
    b=F(3,125);p=np.load(path)["primal"];w=[max(F(0),F.from_float(float(i))) for i in p];den=math.lcm(*(x.denominator for x in w));u=np.array([int(x*den) for x in w],dtype=object)
    out=[]
    for n,arr,d in pricing(np.asarray(u,dtype=float)/float(sum(u)),b):
        m=F(int(arr@u),d*sum(u));assert m<0;out.append(dict(label=n,margin=str(m),display=float(m)))
    import hashlib
    dst=D/("c4_"+tag+"_pricing.json");dst.write_text(json.dumps(dict(primal=path.name,sha256=hashlib.sha256(path.read_bytes()).hexdigest(),examples=out),indent=2),encoding="utf-8")
    print(dst.name,len(out),out[:1])
if __name__=="__main__":
    root=D.parents[2]
    for tag,path in [("x240",root/"c4_master"/"c4x240_primal.npz"),("w240c",root/"c2_global"/"ratchet"/"c3w240c_primal.npz")]:
        if path.is_file():run(path,tag)


