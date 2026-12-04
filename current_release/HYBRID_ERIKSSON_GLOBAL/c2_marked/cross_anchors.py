"""Cross separately certified four-vertex scalar bounds on two independent tuples."""
import os
for opt in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","MKL_NUM_THREADS"):os.environ[opt]="3"
from fractions import Fraction as F
from functools import lru_cache
import itertools,math,sys
import numpy as np
from disjoint_four import ROOT,tables,read,put,prior
import range_four_check as audit

@lru_cache(None)
def feature(token,b,l,h,I,check=True):
    if token.startswith("type"):
        idx=int(token[4:]);assert 0<=idx<7
        return tuple(F(int(q==idx)) for q in range(7))
    side,seal=token[0],token[1:]
    assert side in ("L","U") and len(seal)==64
    f=ROOT/"anchors"/(seal+".json");scope=read(f)
    assert audit.digest(f)==seal and b>=F(scope["b"]) and F(scope["lo"])<=l<h<=F(scope["hi"]) and I>=F(scope["I"])
    if check:audit.lifted("LIFT4_"+seal,b,l,h,I)
    low,high=map(F,scope["bounds"]);v=list(map(F,scope["contrast"]))
    return tuple(z-low for z in v) if side=="L" else tuple(high-z for z in v)

@lru_cache(None)
def production(key,b,l,h,I):
    _,s,t=key.split("_");u=feature(s,b,l,h,I);v=feature(t,b,l,h,I)
    du=math.lcm(*(x.denominator for x in u));dv=math.lcm(*(x.denominator for x in v))
    a=np.array([int(x*du) for x in u],dtype=object);z=np.array([int(x*dv) for x in v],dtype=object)
    return key,tables()[0].reshape(410,-1).astype(object)@np.outer(a,z).ravel(),70*du*dv

@lru_cache(None)
def checked(key,b,l,h,I):
    _,s,t=key.split("_");u=feature(s,b,l,h,I);v=feature(t,b,l,h,I)
    vals=np.zeros(410,dtype=object);alt=audit.tables()
    for i,ai in enumerate(u):
        for j,bj in enumerate(v):vals+=alt[:,i,j].astype(object)*(ai*bj/70)
    return vals

def available(b,l,h,I):
    tokens=["type"+str(i) for i in range(7)]
    for p in (ROOT/"anchors").glob("*.json"):
        if len(p.stem)!=64:continue
        r=read(p)
        if b>=F(r["b"]) and F(r["lo"])<=l<h<=F(r["hi"]) and I>=F(r["I"]):
            tokens.extend(side+p.stem for side in ("L","U"))
    for s,t in itertools.combinations_with_replacement(tokens,2):
        if s.startswith("type") and t.startswith("type"):continue
        if s==t or (s[1:]==t[1:] and not s.startswith("type")):continue
        yield "BI4_"+s+"_"+t

def gates(tag,b,I):
    data=read(ROOT/(tag+"_disjoint_four.json"));l,h=map(F,data["density_box"]);p,d=prior(tag)
    M=np.array([[F(z) for z in row] for row in data["joint"]]);mu=M.sum(axis=1)
    records=[]
    for key in available(b,l,h,I):
        _,s,t=key.split("_");u=np.array(feature(s,b,l,h,I));v=np.array(feature(t,b,l,h,I))
        z=u@M@v;_,a,den=production(key,b,l,h,I);raw=checked(key,b,l,h,I)
        assert np.array_equal(a*F(1,den),raw) and sum(p*raw)/d==z
        records.append(dict(name=key,price=z,first=u@mu,second=v@mu))
    records.sort(key=lambda r:r["price"])
    path=ROOT/(tag+"_crossgate_"+str(b).replace("/","d")+".json")
    put(path,dict(scope=[b,l,h,I],count=len(records)*410,rows=records))
    print(tag,"crossed",len(records),"negative",sum(r["price"]<0 for r in records),"min",float(records[0]["price"]) if records else None)
if __name__=="__main__":gates(sys.argv[1],F(sys.argv[2]),F(sys.argv[3]))
