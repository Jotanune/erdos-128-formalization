"""Cross-check a complete C4 slab using independent enumerators for each summand."""
import os
for opt in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","MKL_NUM_THREADS"):os.environ[opt]="3"
from pathlib import Path
from fractions import Fraction as F
import inspect,json,sys,hashlib,math
from itertools import combinations
from functools import lru_cache
import numpy as np
import verify_slab
P=Path(__file__).resolve().parent;H=P.parent;C=H/"c4_master"
sys.path.insert(0,str(H/"sources"/"second"/"verify"));import verify_zero_float as names
@lru_cache(None)
def tables():
    path=P/"rooted_density_grams.npz";report=json.loads((P/"local_gram_independent.json").read_bytes())
    assert report["all_differences_zero"] and report["table_sha256"]==hashlib.sha256(path.read_bytes()).hexdigest()
    with np.load(path) as f:return {k:f[k].astype(object) for k in f}
@lru_cache(None)
def moments():
    out=[]
    for g in names.gen_tf_graphs_up_to(8)[8][1]:
        edges=[e for e in combinations(range(8),2) if g[e[0]][e[1]]]
        m=[F(1)]
        for k in range(1,5):
            n=sum(len({v for edge in matching for v in edge})==2*k for matching in combinations(edges,k))
            m.append(F(n*2**k*math.factorial(k),math.perm(8,2*k)))
        out.append(m)
    return out
def extra(key,b,l,h):
    if key.startswith("LG_"):
        _,n,t,ti,label,vec=key.split("_");n,t,ti=map(int,(n,t,ti))
        q=np.array([int(v) for v in vec.split(",")],dtype=object)
        d=tables();M=d[f"m{n}_{t}_{ti}"];assert q.size==M.shape[1]==M.shape[2] and any(q)
        small=(M@q)@q;norm=math.factorial(n)
        if n==4:
            assert label=="interval"
            weights=d["A4"]@np.array([-l*h,l+h,-F(1)],dtype=object);norm*=420
        else:
            assert n==6 and label in ("lower","upper")
            weights=(d["A6"][:,:,1]-l*d["A6"][:,:,0]) if label=="lower" else h*d["A6"][:,:,0]-d["A6"][:,:,1]
            norm*=28
        return np.array([F(z,norm) for z in weights@small],dtype=object)
    if key.startswith("RHOSOS_"):
        _,mode,z=key.split("_");z=F(z)
        assert mode in ("upper","lower","both")
        c=[z*z,-2*z,F(1)]
        for f in ([(h,-1)] if mode=="upper" else [(-l,1)] if mode=="lower" else [(-l,1),(h,-1)]):
            c=[(c[j]*f[0] if j<len(c) else 0)+(c[j-1]*f[1] if j else 0) for j in range(len(c)+1)]
        return np.array([sum(v*w for v,w in zip(c,m)) for m in moments()],dtype=object)
    sys.path.insert(0,str(H/"c2_physical"/"next"/"fractional"))
    from verified_columns import verified_column
    return np.array(verified_column(key,b,l,h),dtype=object)
def replay(path):
    f=verify_slab.run;src=inspect.getsource(f)
    token='        if len(label)==4 and label[1] in ("L","S"):'
    assert src.count(token)==1
    src=src.replace(token,'''        if len(label)==1:
            regional+=mu*extra(key,b,lo,hi);continue
'''+token)
    src=src.replace('name="slabcheck_"+path.stem[5:]','name="audit_"+path.stem')
    ns=dict(f.__globals__,extra=extra);exec(compile(src,"independent_C4_slab","exec"),ns);ns["run"](path)
if __name__=="__main__":
    for tag in sys.argv[1:]:
        data=json.loads((C/(tag+"_partition.json")).read_bytes())
        for name,l,h,v in data["accepted"]:replay(C/(name+".json"))
