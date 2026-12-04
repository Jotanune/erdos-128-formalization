"""Exact integer table of degree-cap extensions for a marked six-site event."""
import os
for opt in ("OPENBLAS_NUM_THREADS","OMP_NUM_THREADS","MKL_NUM_THREADS"):os.environ[opt]="1"
from fractions import Fraction as F
from pathlib import Path
from functools import lru_cache
from collections import defaultdict
import itertools,json
import numpy as np
HERE=Path(__file__).resolve().parent
H=HERE.parents[1]
def cap_at(b):
    b=F(b)
    if b<=F(3,128):raise ValueError("the independent cap needs b>3/128")
    def legal(k):
        a=F(k,10**6)
        return F(1,3)<=a<=F(3,8) and 3*a*a/2-5*a/4+F(9,32)<b
    lo,hi=333333,375000
    if not legal(hi):raise ValueError("no cap available on [1/3,3/8]")
    while hi-lo>1:
        m=(lo+hi)//2
        if legal(m):hi=m
        else:lo=m
    assert legal(hi)
    return F(hi,10**6)
def current():
    p=H/'audit/bridge_tables.json'
    return json.loads(p.read_bytes())
def adjacent(mask,n):
    g=[[0]*n for _ in range(n)]
    for i,(u,v) in enumerate(itertools.combinations(range(n),2)):g[u][v]=g[v][u]=(mask>>i)&1
    return g
def pack(g,p):
    return sum(g[u][v]<<k for k,(u,v) in enumerate(itertools.combinations(p,2)))
@lru_cache(None)
def tables():
    d=current();lut={};pairs=list(itertools.combinations(range(6),2))
    for idx,mask in enumerate(d['graph6_masks']):
        g=adjacent(mask,6)
        for perm in itertools.permutations(range(6)):
            key=pack(g,perm)
            if key not in lut:lut[key]=[idx,[6]*6]
            ti,orb=lut[key];assert ti==idx
            for i,j in enumerate(perm):orb[i]=min(orb[i],j)
    data={}
    def add(key,t,seen):
        if key not in data:data[key]=np.zeros((2,410),dtype=np.int64)
        data[key][0,t]+=2;data[key][1,t]+=seen
    for t,mask in enumerate(d['graph8_masks']):
        g=adjacent(mask,8)
        for s in itertools.combinations(range(8),6):
            m=pack(g,s);ti,orbit=lut[m];e=m.bit_count()
            outside=[i for i in range(8) if i not in s]
            for j,u in enumerate(s):
                k=sum(g[u][v] for v in s)
                edges=sum(g[u][v] for v in outside)
                add('DGE7_'+str(e)+'_'+str(k),t,edges)
                add('DGO7_'+str(ti)+'_'+str(orbit[j]),t,edges)
    for family in ('DGE7','DGO7'):
        assert np.all(sum(x[0] for k,x in data.items() if k.startswith(family))==336)
    return data
def row(key,b):
    cp=cap_at(b);counts,edges=tables()[key]
    return key,cp.numerator*counts-cp.denominator*edges,336*cp.denominator
def keys():
    return sorted(tables())

