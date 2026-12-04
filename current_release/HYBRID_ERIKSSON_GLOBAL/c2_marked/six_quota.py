"""Integrate six-root fractional quotas with the exact cut-floor proof of each master interval."""
import os
for opt in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","MKL_NUM_THREADS"):os.environ[opt]="3"
from functools import lru_cache
from fractions import Fraction as F
import sys,math
from pathlib import Path
import numpy as np
from c4_portfolio import ROOT,read
path=ROOT.parent/"margin/closure489"
sys.path.insert(0,str(path))
import frc6_rows as impl
import frc6_prove as replay
for opt in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","MKL_NUM_THREADS"):os.environ[opt]="3"

@lru_cache(None)
def keys():
    data=read(path/"frc6_portfolio.json")
    return sorted({r["label"] for profile in data.values() for r in profile["candidates"]})
@lru_cache(None)
def row(key,b,l,h,I):
    assert 8*b<=l<h<=F(1,2) and 0<=I<=F(2,47)
    t,mode,q,sign=impl.parse(key);E,M,_=impl.tables()[t]
    den=q.denominator;v=np.array([q.numerator]+[den if s=="+" else -den for s in sign],dtype=object)
    a,c,f,k=impl.coef(mode,b,h,I);D=math.lcm(*(x.denominator for x in (a,c,f,k)));pair=np.outer(v,v).ravel()
    e=int(a*D)*den**2+int(f*D)*pair;m=int(c*D)*den**2+int(k*D)*pair
    return key,impl.projected(E,e)+impl.projected(M,m),D*den**2*40320
@lru_cache(None)
def rec(t):return replay.recount([t])
@lru_cache(None)
def audited(key,b,l,h,I):
    assert 8*b<=l<h<=F(1,2) and 0<=I<=F(2,47)
    t,mode,q,sg=impl.parse(key)
    factors=(F(1,4),-I,F(1,4),F(0)) if mode=="MC" else (F(1,4),(h/2-4*b)*F(mode)/2-2*b,F(1,4),(h/2-4*b)/(2*F(mode))-2*b)
    a,d=replay.independent(rec(t),t,q,sg,factors)
    return np.array(a,dtype=object)*F(1,d)
def improve(prior,b,l,h,I):
    # Reoptimize the empty coordinate for each observed binary assignment and balance penalty.
    candidates=[];classes={}
    for key in keys():
        t,mode,q,sg=impl.parse(key);classes.setdefault(t,set()).add((mode,sg))
    for t,assignments in classes.items():
        E,M,ms=impl.tables()[t];n=len(ms);e=np.asarray(prior@E).reshape(n,n);m=np.asarray(prior@M).reshape(n,n)
        for mode,sg in assignments:
            a,c,f,k=map(float,impl.coef(mode,b,h,I));B=f*e+k*m
            signs=np.array([1 if s=="+" else -1 for s in sg]);theta=((B[0,1:]+B[1:,0])@signs)
            u=-theta/(2*B[0,0]) if B[0,0]>0 else (-1 if theta>0 else 1);u=F(float(np.clip(u,-1,1))).limit_denominator(1024)
            x=np.r_[float(u),signs];score=(a*e.sum()+c*m.sum()+x@B@x)/40320
            if score<0:candidates.append((score,impl.key_of(t,mode,u,signs)))
    for _,key in sorted(set(candidates))[:12]:yield row(key,b,l,h,I)

