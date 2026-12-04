"""Price E[dW] against simultaneous site bounds from the physical purchases."""
import os
for v in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","MKL_NUM_THREADS"):os.environ[v]="1"
import math,warnings
from fractions import Fraction as Q
import numpy as np
from scipy.optimize import linprog,OptimizeWarning
warnings.filterwarnings("ignore",category=OptimizeWarning)
DELTA=Q(373,1000)
def max_quad(A,B,C,l,h):
    if l>h:return None
    v=[(A*l+B)*l+C,(A*h+B)*h+C]
    if A<0 and l<-B/(2*A)<h:v.append(C-B*B/(4*A))
    return max(v)
def support(K,mu,s,r0,r1,ql,qh,dmax,alpha,top,t,b,lam,cs):
    value=None
    for side,(l,h) in enumerate([(Q(0),min(t,dmax)),(max(Q(0),t),dmax)]):
        for low,(dl,dh) in enumerate([(Q(0),qh),(ql,dmax)]):
            l1=max(l,dl);h1=min(h,dh)
            if l1>h1:continue
            if side==0:A,B,C=alpha,-alpha*t,Q(0)
            else:A,B,C=-alpha,top+alpha*t,-top*t
            if low==1 and side==1:A=0;B=1-cs;C=-(1-cs)*t
            if low==0:A-=lam*(1+K);B+=2*K*lam;C+=lam*(mu-K)
            else:A-=lam;B+=lam*s
            B-=b;C+=max(b*r0,b*r1)
            w=max_quad(A,B,C,l1,h1)
            value=w if value is None else max(value,w)
    assert value is not None
    return value
def price(T,I,x,f,rho,il,nav=128):
    y=1-x;k=Q(1,2)-x;tq=k/y;K=4*T
    ph=x*(I+x*k/2)-T;lam=f*ph/x;mu=(I+x*k/2-T-lam)/(y*y);r=2*mu
    s=r+(1-f)*ph/(y*y*k);L=(rho/2-max(il,I-lam))/(x*y);a=y/x;top=DELTA/x;mx=DELTA/(2*y)
    cs=Q(1,2)-lam/(x*k)
    A=[];B=[]
    for j in range(nav+1):
        for d in [mx*j/nav] + ([tq] if j==0 else []):
            for low in ([True,False] if d==tq else [d<tq]):
                C=(mu-K*(1-d)**2 if low else s*d)-d*d
                for W in [a*d,(1-cs) if not low else top-a*d]:
                    A.append([-float(W),-float(d-r),float(C),-1]);B.append(-float(d*W))
    opt=linprog([float(L),0,0,1],A_ub=np.asarray(A),b_ub=np.asarray(B),bounds=[(0,None),(None,None),(0,100),(None,None)],method="highs",options={"threads":1})
    if opt.status!=0:return None
    t,b,ell=[Q(round(float(z)*10**6),10**6) for z in opt.x[:3]]
    val=support(K,mu,s,r,r,tq,tq,mx,a,top,t,b,ell,cs)
    return t,b,ell,r-2*(t*L+val)
if __name__=="__main__":
    import sys
    z=price(*(Q(v) for v in sys.argv[1:]))
    print([(str(v),float(v)) for v in z] if z else "unavailable")

