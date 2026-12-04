"""Reprice previously discovered ordinary squares at a nearby marginal and transfer the cheapest directions."""
import os
for opt in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","MKL_NUM_THREADS"):os.environ[opt]="3"
from collections import defaultdict
from fractions import Fraction as F
import math
import numpy as np
from c4_portfolio import slabs,ROOT,read

def select(p,l,h,exclude):
    near=[]
    for f in ROOT.glob("*_directions.json"):
        seg=f.stem.split("_")
        if len(seg)!=4:continue
        try:a,z=map(lambda s:F(s.replace("d","/")),seg[1:3])
        except ValueError:continue
        if not (a<=h and l<=z):continue
        near.append((abs(a+z-l-h)+abs(z-a-h+l)/3,-f.stat().st_mtime,f))
    grams=slabs.repo()[0];by={};catalog=defaultdict(set)
    for _,_,f in sorted(near)[:5]:
        if f==exclude:continue
        for key,c,v in read(f):
            if key.startswith("gram_") and len(v) and max(map(abs,v))<=100000:
                catalog[key].add(tuple(v))
    chosen=[]
    for key,vs in catalog.items():
        _,t,i=key.split("_");A=grams[int(t),int(i)];n=math.isqrt(A.shape[1])
        W=np.asarray(p@A).reshape(n,n)/40320
        vs=sorted(vs);v=np.array(vs,dtype=float);norm=(v*v).sum(axis=1)
        scores=((v@W)*v).sum(axis=1)/np.maximum(norm,1)
        # Keep a share per root type so that a single scale cannot consume the pool.
        for j in np.argsort(scores)[:16]:
            chosen.append((float(scores[j]),key,vs[j]))
    return [(k,["1"],list(v)) for s,k,v in sorted(chosen)[:260]]

