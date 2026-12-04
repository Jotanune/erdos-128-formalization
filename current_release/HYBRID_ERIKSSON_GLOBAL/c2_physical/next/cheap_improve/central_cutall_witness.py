"""Rational falsifier for the projected central relaxation. Energies count edges once."""
import os
for v in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","MKL_NUM_THREADS"): os.environ[v]="1"
import math,json
from fractions import Fraction as Q
from pathlib import Path
out=Path(__file__).parent
def sqrt_down(x):return Q(math.isqrt((x*10**18).numerator//(x*10**18).denominator),10**9)
def candidate(T,f,hi=Q(3197,10000),i=Q(1,25)):
    I=i;x=Q(2,5);y=1-x;k=Q(1,2)-x;p=1/(2*y);q=k/y
    ph=x*(I+x*k/2)-T
    if ph<0:return
    lam=f*ph/x;j=I+x*k/2-T-lam
    mu=j/y**2;r=2*mu;sig=(1-f)*ph/(y*y*k);c=(T-(i-j))/(x*k);K=4*T
    if sig<0:return
    L=(hi/2-i)/(x*y); V=r*sig;m=sqrt_down(V/(r*r+V))
    if m==0:return
    eta=(sqrt_down((r-q)**2+V)-(r-q))/2
    pen=max(0,L-c+y/x*(mu-p*K*(1-q)));D=r*(1-2*c)+2*eta*pen/p
    E=min(D,((sqrt_down(V)+sqrt_down(V+4*r*D))/2)**2)
    S=max(Q(0),(2*(r*r+V)-12*E)/r)
    z=sqrt_down(V)/r;nn=((z+sqrt_down(z*z+Q(16,27)))/2)**2
    bias=min(m,z*sqrt_down(nn));av=2*L-1;t=max(0,min(1,(m-av)/(2*m)));vw=L*(1-L)-y/x*(r+D)/2
    if vw<0 or (r*(1-2*L)-D)**2>4*V*vw:return
    hcap=1-2*y/x*(r+D)+sqrt_down(V)/(2*r)
    if hcap<0:return
    t=min(t,sqrt_down(hcap));bias=min(bias,av+(m-av)*t-m*t*t)
    ceiling=x*x*D/(2*r)+y*y*D/2+x*y*(1+bias-S)/4
    if ceiling<i or (r*(1-2*L)-D)**2>4*V*L*(1-L):return
    assert (r*r+V)*m*m<=V and 0<=V<=r*sig
    assert 0<=eta and 4*eta*(r-q+eta)<=V and 0<=D<=r*(1-2*c)+2*eta*pen/p
    assert (r*(1-2*L)-D)**2<=4*V*L*(1-L)
    assert 0<=E<=D and (E-r*D)**2<=V*E and S*r>=2*(r*r+V)-12*E
    assert (nn-Q(4,27))**2*r*r<=V*nn and (bias<=0 or bias*bias*r*r<=V*nn)
    assert bias<=av+(m-av)*t-m*t*t and bias<=m and (av<=m<=1)
    assert 2*(i+x*y*L)==hi
    return dict(T=T,I=i,x=x,j=j,mu=mu,r=r,sigma=sig,f=f,xMassMean=L,density=hi,V=V,m=m,eta=eta,D=D,E=E,S=S,n=nn,B=bias,upper=ceiling,gap=ceiling-i)
if __name__=="__main__":
    res={}
    for T in (Q(239,10000),Q(19,800)):
        for top in [Q(3197,10000),Q(319,1000),Q(317,1000),Q(315,1000),Q(31,100),Q(3,10)]:
            candidates=[v for f in range(1,100) if (v:=candidate(T,Q(f,100),top))]
            if candidates:
                w=max(candidates,key=lambda v:v["gap"]);res[str(T)+":"+str(top)]={k:str(a) for k,a in w.items()}
                print(T,top,"gap",float(w["gap"]),w["f"])
    (out/"central_obstructions_cutall.json").write_text(json.dumps(res,indent=2))




