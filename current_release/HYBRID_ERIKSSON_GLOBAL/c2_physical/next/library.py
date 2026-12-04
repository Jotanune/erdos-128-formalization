"""Two-arm price oracle. Integers and positive common denominators in Eriksson's original host order."""
from arms import *
from functools import lru_cache
@lru_cache(None)
def tables():return load()
def encode(t,h,ell,a,k,v):return f"ARMS_{t}_{h}_{ell}_{a}_{k}_{v}"
def regenerate(name,b,cap=HI/2):
    _,t,h,ell,a,k,cs=name.split("_");t,h,a,k=map(int,(t,h,a,k));ell=F(ell)
    assert t in (4,5) and abs(a)<=1 and abs(a)+abs(1+k)<=2 and ell>0 and b>=0 and cap>=4*b
    v=np.array([1 if c=="+" else -1 for c in cs],dtype=int);assert set(cs)<={"+","-"} and len(v)==tables()[t,h].shape[-1]
    nums,d=vector(tables()[t,h],t,F(b),ell,a,k,v,F(cap))
    return name,nums,d
def bank(b,cap=HI/2):
    tags=set()
    for path in D.glob("*_cuts.json"):
        for r in json.loads(path.read_bytes()):
            t,h,_,ell,a,k,sg=r["rule"];tags.add(encode(t,h,ell,a,k,sg))
    for label in sorted(tags):yield regenerate(label,b,cap)
def separate(p,b,max_count=85,seed=1284,cap=HI/2):
    if cap!=HI/2:raise ValueError("the discovery heuristic currently uses 3197/20000 energy cap")
    z=np.asarray(p,dtype=float);b=F(b);rng=np.random.default_rng(seed);hits={}
    for (t,h),V in tables().items():
        obs=np.tensordot(V,z,axes=([1],[0]))/DEN
        if obs[0].sum()<1e-10:continue
        for ell in map(F,("1/24","1/16","1/10","1/6","1/4","1/3","1/2")):
            for a,k in VERTS+[(0,0)]:
                val,sg=spin(obs,t,b,ell,a,k,rng)
                if val< -1e-10:
                    label=encode(t,h,ell,a,k,"".join("+" if x==1 else "-" for x in sg));hits[label]=val
    for label in sorted(hits,key=hits.get)[:max_count]:yield regenerate(label,b,cap)

