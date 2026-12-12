#!/usr/bin/env python3
"""Compute the full eight moments on all hosts from the decoded fields."""
import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent))
from core import *

def raw(table,m,t):
    N,_,n,g,ix,plus,q,X,V=table
    mark=(1<<(m-1)) if m else 0
    e=d=p=u=v=a=b=c=0
    for i,j,z,h,pair,_,ct in t:
        x,y=plus[ix[i]],plus[ix[j]]
        x0,y0=x-g,y-g
        if q is not None:
            k,l=ix[z],ix[h]
            if X is not None:
                v+=ct*(g*g*X[k*n+l]+x0*y0*V[k*n+l])
            W=ct*q[k]*q[l]
        else:
            W=ct
        u+=W
        if pair:e+=W*x*y
        d+=W*(x0+y0)
        p+=W*x0*y0
        if m:
            r=x if i&mark else 0
            s=y if j&mark else 0
            a+=W*(r+s)
            b+=W*(x0*s+y0*r)
            c+=W*r*s
    return e,d,p,u,v,a,b,c

def run():
    k=read_atlas()
    entries=layout()
    f=fields()
    assert {i for i,_,_ in entries}==set(f)
    for i,m,j in entries:
        N,G,n,g,*_=f[i]
        assert N==(4 if j<7 else 6) and cols(G,N)==k[j] and 0<=m<=N
    totals=0
    for h in range(410):
        hosts=tile(h)
        values=saved(h)
        for t,(i,m,j)in enumerate(entries):
            result=raw(f[i],m,hosts[j])
            assert result==values[t],(h,i,m,j)
            totals+=len(result)
    classes=Counter(('one'if row[6]is None else 'square' if row[7]is None else 'matrix')for row in f.values())
    print(json.dumps(dict(fields=len(f),classes=classes,slots=len(entries),
          hosts=410,components_recomputed=totals),indent=1))
if __name__=='__main__': run()
