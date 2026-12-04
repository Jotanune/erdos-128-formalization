"""Exact projected relaxation obstruction and the density lower bound for the cheap-cut branch."""
import os
for v in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","MKL_NUM_THREADS"):os.environ[v]="1"
from fractions import Fraction as Q
import json
from pathlib import Path
D=Path(__file__).parent
def sample(t):
    x=Q(2,5);y=1-x;k=Q(1,2)-x;p=1/(2*y);q=1-p;i=Q(1,25);j=i+x*k/2-t;u=i-j
    mu=j/y**2;r=2*mu;sig=(x*j-t*y)/(y*y*k);c=(t-u)/(x*k)
    V=Q(13,25000);m=Q(1,10);L=(1+m)/2
    eta=Q(2,625);D0=Q(3,4000);D1=Q(1,2000);S=Q(19,50);bias=Q(6,125);n2=Q(9,50)
    assert c==Q(1,2) and sig>0 and V<r*sig
    assert (r*r+V)*m*m<=V
    assert 4*eta*(r-q+eta)<=V # one-sided deficit inequality
    assert D0<=r*(1-2*c)+2*eta/p*(L-c+y/x*(mu-p*4*t*(1-q)))
    assert 0<D1<D0 and (D1-r*D0)**2<=V*D1
    assert S*r>=2*(r*r+V)-12*D1 and 0<S<1
    assert n2>Q(4,27) and (n2-Q(4,27))**2*r*r<=V*n2 and bias*bias*r*r<=V*n2
    price=x*x*D0/(2*r)+y*y*D0/2+x*y*(1+bias-S)/4
    assert price>i
    density=64*t/3-6*i
    assert t>=9*i/16 and 2-3*i/(4*t)>=Q(2,3) and density>Q(1243,5000)
    return {k:str(v) for k,v in dict(T=t,x=x,i=i,j=j,variance=V,low_deficit=eta,mu=mu,r=r,sigma=sig,mean_trace=m,D=D0,D1=D1,S=S,norm_square_nu=n2,bias=bias,second_cut_ceiling=price,gap=price-i,global_density_floor=density,witness_density=2*(i+x*y*L)).items()}
if __name__=="__main__":
    v=[sample(Q(239,10000)),sample(Q(19,800))]
    (D/"projected_obstructions.json").write_text(json.dumps(v,indent=2),encoding="utf-8")
    print([(a["T"],a["gap"],a["global_density_floor"]) for a in v])

