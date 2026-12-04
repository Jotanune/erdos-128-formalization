"""Evaluate the physical quartic moment identity on six weighted graphs with repeated vertices allowed."""
import os
for opt in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","MKL_NUM_THREADS"):os.environ[opt]="3"
from fractions import Fraction as F
import itertools,math
from rooted_cut_verify import named
from density_quartic import ROOT,put,base,scalar_poly,tables
def run():
    results=[]
    for name,G in named().items():
        n=len(G)
        for w in ([1]*n,[1+(7*i+2)%5 for i in range(n)]):
            N=sum(w);m=sum(w[i]*w[j]*G[i][j] for i,j in itertools.product(range(n),repeat=2))
            rho=F(m,N*N);l=max(F(0),rho-F(3,80));h=min(F(1,2),rho+F(1,64));assert l<=rho<=h and l<h
            z=(rho-l)/(h-l);pvec=[F(1)]
            for k in range(4):
                # Ordered pairs of sites, sampled independently at each step.
                pvec.append(sum(pvec[-1]*w[i]*w[j]*G[i][j] for i,j in itertools.product(range(n),repeat=2))/(N*N))
            assert pvec==[rho**k for k in range(5)]
            costs=[]
            for key in base():
                _,mode,s=key.split("_");v=list(map(int,s.split(".")))
                value=sum(c*z**i for i,c in enumerate(v))**2*(1 if mode=="A" else z*(1-z))
                poly=scalar_poly(key,l,h)
                assert value==sum(a*b for a,b in zip(poly,pvec)) and value>=0
                costs.append(value)
            results.append(dict(graph=name,weights=w,min_price=min(costs),rho=rho,identities=len(costs)))
    assert len(results)==12
    put(ROOT/"quartic_physical.json",dict(controls=results,host_moments=2050,mismatch=0))
if __name__=="__main__":run()
