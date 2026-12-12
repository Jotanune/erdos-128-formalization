#!/usr/bin/env python3
"""Directed rounding before averaging. Uses only this review's independent.py.
The two inputs to the latter are data, never Python source from the article.
"""
from pathlib import Path
import json
import sys
from itertools import chain
from hashlib import sha256
from math import factorial
sys.path.insert(0,str(Path(__file__).resolve().parent))
import independent as a

if not __debug__:
    raise RuntimeError("Run with assertions enabled")

def check(root):
    c,_,report=a.load(root)
    C=a.hosts()
    E={r:a.partition(C,r) for r in (0,2,4,6)}
    six=[E[6][c['six_template_order'].index(i)] for i in range(38)]
    exact=a.Receipt(c['fac']['weights'])
    N=410
    V=[0]*N
    counts=[0]*N
    scale=10**6*factorial(8)
    D=10**14*scale
    # Group equal unrounded charges within one row before rounding.
    # A charge is repeated with the full multiplicity of the ordered sample.
    def add(L,values):
        h=[0]*N
        packed={}
        for key,vector in L.uses.items():
            n=values(key)
            if n==0:
                continue
            if n not in packed:
                packed[n]=a.Counter()
            packed[n].update(vector)
        for n,freq in packed.items():
            for j,f in freq.items():
                h[j]+=n*f
        base=max(map(abs,h))
        assert base>0
        multiplier=exact.w[exact.i]*scale
        for n,freq in packed.items():
            q=a.ceil_signed(n*multiplier,base)
            for j,f in freq.items():
                V[j]+=q*f
                counts[j]+=f
        exact.add(h)
        return h
    for L in six:
        # Use the same ordered type frequencies as for a purchase.
        # Independently recover the automorphism factor by comparing to
        # six-subset counts in every host.
        low=add(L,lambda k:25*k[0]-4)
        top=add(L,lambda k:7751-40000*k[0])
        t,s=L.densities
        factor=2*len(a.label(L.T)[1])
        for j in range(N):
            assert low[j]==factor*(21*s[j]-4*t[j])
            assert top[j]==factor*(7751*t[j]-32249*s[j])
    assert exact.i==76
    for row in c['policies']:
        k=row[0]
        L=six[k] if len(row)==7 else E[4][k]
        charge=a.Charges(row,L)
        if len(row)==7:
            add(L,lambda z:charge.pair[z][0])
        else:
            def triple(z):
                e,x,y,u,v=z
                return sum(l*r for l,r in zip(charge.pair[e,x,y],charge.second[u,v],strict=True))
            add(L,triple)
    assert exact.i==2365
    for L,U in zip(chain.from_iterable(E.values()), c['fac']['factors'],strict=True):
        h=a.gram(L,U)
        exact.add(h,gram=True)
        for j,k in enumerate(h):
            V[j]+=k
    assert exact.i==2413 and exact.sums[18]==c['agg']
    for j in range(N):
        # The exact rational total exceeds the 30-digit upper sum
        # reduced by one unit for each of the 2413 summands.
        upper=exact.sums[30][j]
        assert 0<counts[j]<=2365*factorial(8)
        assert D*(upper-2413)<10**30*V[j]<D*upper+10**30*counts[j]
        assert V[j]<0
    peak=max(V)
    assert peak==-1691855809724515200 and V.count(peak)==1 and V.index(peak)==402
    assert sorted(u.bit_count() for u in list(C[8].values())[402])==[0,0,1,1,1,1,1,5]
    report.update({'scale':D,'largest_nonzero_term_count':max(counts),
      'total_nonzero_terms':sum(counts),'maximum':peak,'attained_only_at':402,
      'total_sha256':a.fingerprint(V),'totals':V})
    return report

if __name__=="__main__":
    if len(sys.argv)!=2:
        raise SystemExit("usage: python -I -S -B check_directed.py PATH_TO_ANC")
    print(json.dumps(check(Path(sys.argv[1])),indent=2,sort_keys=True))
