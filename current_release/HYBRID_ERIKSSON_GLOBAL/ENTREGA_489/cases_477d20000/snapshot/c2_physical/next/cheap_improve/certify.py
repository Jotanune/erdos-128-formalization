"""Exact interval proof for the minimum-cost cut with cost at most 1/25."""
import os
for v in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","MKL_NUM_THREADS"):os.environ[v]="1"
from fractions import Fraction as F
import math,sys,hashlib,time,json
from pathlib import Path
D=Path(__file__).parent;I=F(1,25);T0=F(3,125);x0=F(2,5);half=F(1,2)
def upper_root(a):
    assert a>=0;m=10**14;n=math.isqrt((a*m*m).numerator//(a*m*m).denominator)
    u=F(n+1,m);assert u*u>=a;return u
def original(T):
    delta=T0-T;K=4*T;M=F(203,2000);N=-(3+4*K)*M*M+(1+3*K)*M-K
    assert 0<delta<=F(1,10000) and T>F(9,16)*I and I/2<T
    assert 1+3*K-2*(3+4*K)*M>0 and N<0
    psiL=lambda x:3*x*x/2-5*x/4+F(9,32)
    assert max(x*(I+psiL(x)) for x in [F(1,3),F(3,8)])<T
    # convexity on [1/3,3/8] and factorization on [3/8,1/2], established in received proof.
def box(T,xl,xh,fl,fh):
    K=4*T;delta=T0-T;kl,kh=half-xh,half-xl;yl,yh=1-xh,1-xl
    ql=kl/yh;qh=kh/yl;pl=1-qh
    nearest=max(F(0),xl-x0,x0-xh);far=max(abs(xl-x0),abs(xh-x0))
    ph=delta-nearest**2*(xl/2+F(3,20))
    if ph<0:return None
    plow=max(F(0),delta-far**2*(xh/2+F(3,20)))
    lh=fh*ph/xl;ll=fl*plow/xh
    # psi=x(1/2-x)/2 decreasing in this interval; j=I+psi-T-lambda.
    jl=I+xh*kl/2-T-lh;jh=I+xl*kh/2-T-ll
    ml=max(4*T,jl/yh**2);mh=min(F(203,2000),jh/yl**2);rl=2*ml;rh=2*mh
    if ml>mh:return None
    sh=(1-fl)*ph/(yl**2*kl);sl=(1-fh)*plow/(yh**2*kh)
    # e <= s d on d>q. Here s=r+sigma and sigma>=0 by the received sign argument.
    slr=rl+sl
    cvar=F(0)
    for h in range(99,0,-1):
        cv=F(h,100);res=1-cv;A=K+res
        B=slr-2*K-2*res*rh;C=K-mh+res*rl*rl
        point=max(F(0),min(qh,-B/(2*A)))
        if A*point**2+B*point+C>=0:cvar=cv;break
    if not cvar:return dict(break_reason="quadratic")
    V=rh*sh/cvar;sup=upper_root(V/(rl*rl+V))
    rq=rl-qh;eta=(upper_root(rq*rq+V)-rq)/2
    c=half-lh/(xh*kl);assert c>0 and pl>0
    pen=max(F(0),(1+sup)/2-c+yh/xl*(mh-pl*K*(1-qh)))
    DD=rh*(1-2*c)+2*eta*pen/pl
    assert DD>=0
    De=min(DD,((upper_root(V)+upper_root(V+4*rh*DD))/2)**2)
    S=max(F(0),2*rl-12*De/rl)
    # normalized degree <d> weights the root in Y; makes every row mean mtilde nonpositive.
    # xy increasing for x<=1/2.
    z=upper_root(V)/rl
    bias=min(sup,z*(z+upper_root(z*z+F(16,27)))/2)
    up=xh*xh*DD/(2*rl)+yh*yh*DD/2+xh*(1-xh)*(1+bias-S)/4
    old=I-lh
    return dict(gap=old-up,C=cvar,variance=V,D=DD,old=old,upper=up)
def run(T,step=20000,slices=8):
    original(T);start=time.monotonic();delta=T0-T;rad=upper_root(delta/F(27,80))
    low=math.floor((x0-rad)*step);high=math.ceil((x0+rad)*step);assert F(low,step)>F(3,8)
    worst=None;tested=0;bad=0;failed=0
    for ix in range(low,high):
        xl,xh=F(ix,step),F(ix+1,step)
        for k in range(slices):
            b=box(T,xl,xh,F(k,slices),F(k+1,slices))
            if b is None:continue
            if "gap" not in b:failed+=1;continue
            tested+=1
            if b["gap"]<=0:bad+=1
            if worst is None or b["gap"]<worst["gap"]:worst=dict(b,xlo=xl,xhi=xh,flo=F(k,slices),fhi=F(k+1,slices))
    assert worst
    bound=dict(T=str(T),delta=str(delta),grid=step,slices=slices,ix=[low,high],tested=tested,quadratic_failures=failed,unseparated=bad,all_closed=(not failed and not bad),worst={k:str(v) for k,v in worst.items()},display=float(worst["gap"]),seconds=time.monotonic()-start)
    (D/("bound_"+str(T.numerator)+"d"+str(T.denominator)+".json")).write_text(json.dumps(bound,indent=2),encoding="utf-8")
    print(T,bound["all_closed"],tested,bad,failed,bound["display"],bound["seconds"])
if __name__=="__main__":run(F(sys.argv[1]),*(map(int,sys.argv[2:])))


