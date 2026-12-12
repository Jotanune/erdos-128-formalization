#!/usr/bin/env python3
"""Alternate directed rounding in the formal low-density proof.
Run python -I -S -B check_ordered.py next to check_density.py.
"""
from pathlib import Path
from math import factorial
from itertools import permutations
import sys,json
if not __debug__:raise SystemExit('assertions must be enabled')
sys.dont_write_bytecode=True
sys.path.insert(0,str(Path(__file__).resolve().parent))
import check_density as f

def norm(v):
    assert len(v)==410
    n=max(map(abs,v))
    assert n>0
    return n

def main():
    doc,sig=f.decode('density7751.json.gz')
    cat=f.catalogue()
    masks,events={},{}
    totals=[0]*410
    err=[0]*410
    order=doc['six_template_order']
    assert sorted(order)==list(range(38))
    for k in (0,2,4,6):
        gram,hist,alias,info=f.tables(cat,doc,k)
        if k==6:hist,alias=(f.reorder(z,order)for z in (hist,alias))
        masks[k],events[k]=alias,hist
        for g in gram:
            for j,v in enumerate(g):totals[j]+=v
    w=doc['fac']['weights']
    assert len(w)==2365 and min(w)>0
    def charge(i,n,terms):
        for v,hits in terms:
            num=w[i]*10**6*factorial(8)*v
            rounded=-((-num)//n)
            assert num<=n*rounded<num+n
            for host,c in hits:
                totals[host]+=c*rounded
                err[host]+=c
    guards=f.guards(events[6],cat,order,f.first_guard(cat))
    for i,vector in enumerate(guards):
        g=cat[6][order.index(i//2)]
        code=f.code(g,range(6))
        sym=sum(code==f.code(g,p)for p in permutations(range(6)))
        charge(i,2*sym*norm(vector),
               ((25*z[0]-4 if i%2==0 else 7751-40000*z[0],hits)
                for z,hits in events[6][i//2].items()))
    assert i==75
    for i,row in enumerate(doc['policies'],76):
        k=6 if len(row)==7 else 4
        tariff=f.descriptor(row,masks[k])
        hist=events[k][row[0]]
        v=f.purchase(row,tariff,hist)
        charge(i,norm(v),f.coefficients(row,tariff,hist))
    assert i==2364
    for i,z in enumerate(doc['agg']):
        u=factorial(8)*100
        assert (z-2413)*u<totals[i]<z*u+err[i] and err[i]<=2365*factorial(8)
    peak=max(totals)
    at=[i for i,n in enumerate(totals)if n==peak]
    assert peak==-1691855809724515200 and at==[402]
    assert sorted(map(sum,cat[8][402]))==[0,0,1,1,1,1,1,5]
    print(json.dumps(dict(source=sig,scale=factorial(8)*10**20,maximum=peak,
                          hosts=at,totals=totals,rounding_units_max=max(err)),
                     sort_keys=True,indent=2))

if __name__=='__main__':main()
