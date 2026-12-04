from pathlib import Path
import math,sys,os
for v in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","MKL_NUM_THREADS"):os.environ[v]="1"
from fractions import Fraction as Q
import numpy as np
from scipy.optimize import linprog
from joint_price import max_quad,DELTA
def support(K,mu,s,r0,r1,ql,qh,dmax,alpha,top,t,b,lam,dual):
    assert dual>0
    dcut=t/dual;value=None
    for side,(l,h) in enumerate([(Q(0),min(dcut,dmax)),(max(Q(0),dcut),dmax)]):
        for low,(dl,dh) in enumerate([(Q(0),qh),(ql,dmax)]):
            l1=max(l,dl);h1=min(h,dh)
            if l1>h1:continue
            if side==0:A,B,C=1+dual*alpha,-alpha*t,0
            else:A,B,C=1-dual*alpha,top*dual+alpha*t,-top*t
            if low==0:A-=lam*(1+K);B+=2*K*lam;C+=lam*(mu-K)
            else:A-=lam;B+=lam*s
            B-=b;C+=max(b*r0,b*r1)
            val=max_quad(A,B,C,l1,h1);value=val if value is None else max(value,val)
    assert value is not None
    return value
def price_var(T,I,x,f,rho,il,D,nav=256):
    y=1-x;k=Q(1,2)-x;qt=k/y;K=4*T
    ph=x*(I+x*k/2)-T;loss=f*ph/x;mu=(I+x*k/2-T-loss)/(y*y);r=2*mu
    s=r+(1-f)*ph/(y*y*k);L=(rho/2-max(il,I-loss))/(x*y);a=y/x;top=DELTA/x;mx=DELTA/(2*y)
    A=[];B=[]
    for j in range(nav+1):
        for d in [mx*j/nav] + ([qt] if j==0 else []):
            for low in ([True,False] if d==qt else [d<qt]):
                C=(mu-K*(1-d)**2 if low else s*d)-d*d
                for W in [a*d,top-a*d]:
                    A.append([-float(W),-float(d-r),float(C),float(d*W),-1]);B.append(-float(d*d))
    opt=linprog([float(L),0,0,-float(r-D)/2,1],A_ub=np.asarray(A),b_ub=np.asarray(B),bounds=[(0,None),(None,None),(0,100),(0,100),(None,None)],method="highs",options={"threads":1})
    if opt.status!=0:return None
    t,b,ell,u=[Q(round(float(z)*10**6),10**6) for z in opt.x[:4]]
    if not u:return
    val=support(K,mu,s,r,r,qt,qt,mx,a,top,t,b,ell,u)
    return t,b,ell,u,t*L-u*(r-D)/2-r*r+val
if __name__=="__main__":
    import gate_v5
    T,I,x,f,hi,il=map(Q,sys.argv[1:]);z=gate_v5.calc(T,I,hi,x,x,f,f,il=il,rho_lo=Q(151,500))
    if z:
        a=price_var(T,I,x,f,hi,il,z["D"]);print("prior",float(z["V"]),"new",[(str(v),float(v)) for v in a] if a else None)

