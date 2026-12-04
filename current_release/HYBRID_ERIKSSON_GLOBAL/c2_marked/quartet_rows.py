"""Install the independently checked four-site physical budgets alongside exact density moments."""
import os
for opt in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","MKL_NUM_THREADS"):os.environ[opt]="3"
from functools import lru_cache
from fractions import Fraction as F
import sys,math
from pathlib import Path
import numpy as np
from disjoint_four import tables
from range_four_check import tables as verification_tables
from c4_portfolio import ROOT,read
import density_quartic as hq

@lru_cache(None)
def api():
    path=ROOT.parent/"margin/closure489"
    assert read(path/"s4p_verified.json")["host_prices"]>=2439500
    sys.path.insert(0,str(path))
    try:
        import s4p_rows,s4p_verify
    finally:
        for opt in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","MKL_NUM_THREADS"):os.environ[opt]="3"
    return s4p_rows,s4p_verify

@lru_cache(None)
def coeffs(l,h,I,ind):
    x,y=api();i=min(I,F(1,25))
    return y.independent_factors(l,h,i) if ind else x.factors(l,h,i)[0]
@lru_cache(None)
def column(key,b,l,h,I,ind):
    assert 8*b<=l<h<=F(1,2) and 0<I<=F(2,47)
    prefix,a,c=key.split("_");x,_=api();assert prefix=="S4P" and key in x.keys()
    factors=coeffs(l,h,I,ind);u=factors[a];v=factors[c]
    Q=verification_tables() if ind else tables()[0]
    dd=np.outer(u,v).ravel()
    den=math.lcm(*(z.denominator for z in dd))
    raw=Q.reshape(410,-1).astype(object)@np.array([int(z*den) for z in dd],dtype=object)
    return raw,den*70
def row(key,b,l,h,I):
    if key.startswith("HQ4_"):return hq.row(key,l,h)
    a,d=column(key,b,l,h,I,False)
    return key,a,d
def audited(key,b,l,h,I):
    if key.startswith("HQ4_"):return hq.checked(key,l,h)
    raw,d=column(key,b,l,h,I,True)
    return raw*F(1,d)
def initial(b,l,h,I):
    x,_=api()
    for k in (*x.keys(),*hq.base()):yield row(k,b,l,h,I)

