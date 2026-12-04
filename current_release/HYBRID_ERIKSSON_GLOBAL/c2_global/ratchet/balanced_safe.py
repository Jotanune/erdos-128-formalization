from library_bootstrap import arms,physical
from pathlib import Path
import json,math
from fractions import Fraction as F
import numpy as np
import balanced
assert Path(balanced.__file__).resolve()==physical/"balanced.py"
def row(label,b,l,h):
    pre,t,lam,a,k,sg=label.split("_");assert pre=="BAL"
    t,a,k=int(t),int(a),int(k);lam=F(lam)
    co=balanced.coeff_bal(b,lam,a,k,l/2,h/2)
    if co is None:raise ValueError("invalid common curvature")
    V=arms.tables()[5,t];assert set(sg)<=set("+-") and len(sg)==V.shape[-1]
    d=math.lcm(*(x.denominator for x in co))
    v=np.array([1 if s=="+" else -1 for s in sg],dtype=np.int64)
    prim=balanced.primitives(V,v)
    num=np.array([int(z*d) for z in co],dtype=object)@prim.astype(object)
    return label,num,4*d*balanced.DEN
def bank(b,l,h):
    labels={r["label"] for p in physical.glob("*_balanced.json") for r in json.loads(p.read_bytes())}
    for label in sorted(labels):
        try:yield row(label,b,l,h)
        except ValueError:continue
def separate(p,b,l,h,seed):
    hits=balanced.proposals(p,b,seed,l/2,h/2)
    for k in sorted(hits,key=hits.get)[:95]:yield row(k,b,l,h)

