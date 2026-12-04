"""Exact contraction for binary bipartite U. The cached search only selects a rational.
The returned contraction is accepted by a Bernstein proof or the regional discriminant.
No fitted statistic is used as a physical regional density ceiling.
"""
import os
for variable in ('OMP_NUM_THREADS','OPENBLAS_NUM_THREADS','MKL_NUM_THREADS'): os.environ[variable]='1'
from fractions import Fraction as F
from math import comb
from functools import lru_cache

def bounds(beta,delta,kap,lam,rho_cap):
    b,d,k,l,c = map(F,(beta,delta,kap,lam,rho_cap))
    if not (b>0 and l>0 and k>=0 and abs(d)+k<=F(1,2) and 8*b<=c<=1):
        raise ValueError("inadmissible density, threshold or diamond")
    w=F(1,2)-d;R=c-8*b
    return b,k,l,w,R

def power_coefficients(theta,b,k,l,w,R):
    h=F(theta); scale=8*l*b
    return [h*R*l*l,
            h*R*(2*l-l*l)-4*l*R,
            h*R*(1-2*l)+4*l*R+scale*w,
            -h*R+scale*(w+k),scale*k]

def certify(theta,beta,delta,kap,lam,rho_cap,depth=12):
    b,k,l,w,R=bounds(beta,delta,kap,lam,rho_cap)
    if not (0<=theta<=1):return False,0
    if R==0:return True,0
    po=power_coefficients(theta,b,k,l,w,R)
    bern=[sum(F(comb(i,j),comb(4,j))*po[j] for j in range(i+1)) for i in range(5)]
    def test(c,d):
        if min(c)>=0:return True,1
        if d==0 or c[0]<0 or c[-1]<0:return False,1
        levels=[c]
        while len(levels[-1])>1:
            s=levels[-1];levels.append([(a+b)/2 for a,b in zip(s,s[1:])])
        left,n=test([a[0] for a in levels],d-1)
        if not left:return False,n
        right,m=test([a[-1] for a in reversed(levels)],d-1)
        return right,m+n
    return test(bern,depth)

@lru_cache(maxsize=16384)
def strengthened_theta(beta,delta,kap,lam,rho_cap):
    b,k,l,w,R=bounds(beta,delta,kap,lam,rho_cap)
    if R==0 or w==0:return F(1)
    original=R/(R+2*w*b*l)
    lo,hi=F(0),F(1)
    for _ in range(16):
        mid=(lo+hi)/2
        if certify(mid*original,beta,delta,kap,lam,rho_cap)[0]:hi=mid
        else:lo=mid
    ans=hi*original
    assert ans==original or certify(ans,beta,delta,kap,lam,rho_cap)[0]
    return ans

