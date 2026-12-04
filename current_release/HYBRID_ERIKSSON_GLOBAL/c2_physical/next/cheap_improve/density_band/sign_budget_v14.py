"""Exact cell test for the negative-sigma alternative using planted cut coverage."""
import os
for v in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","MKL_NUM_THREADS"):os.environ[v]="1"
import sys
from fractions import Fraction as Q
import joint_rows
import gate_v3
from certify import upper_root
one=Q(1);H=Q(1,2)
def sign_region(T,I,lo,hi,il,a,b,ml,mh):
    y,z=1-b,1-a;kl,kh=H-b,H-a;K=4*T
    if mh<ml:return "empty"
    N=lambda u:-(3+4*K)*u*u+(1+3*K)*u-K
    assert 1+3*K-2*(3+4*K)*mh>0
    if N(mh)<0:return "pure"
    jl=ml*y*y;jh=mh*z*z
    if a*jl>=T*z:return "positive"
    if jl>I:return "empty"
    q0,qt=kl/z,kh/y;p0=1-qt
    if qt>=1:return
    qmax=I+(hi/2-I)*qt-T
    if jl*(1-qt*qt)>qmax:return "empty"
    el=(a*jl-T*z)/(y*y*kl);eu=min(0,(b*jh-T*y)/(z*z*kh)) if b*jh<T*y else Q(0)
    rl,rh=2*ml,2*mh
    c=(T-I+jl)/(a*kh);L=min(one,(hi/2-il)/(a*(1-a)))
    L0=max(Q(0),(lo/2-I)/(b*(1-b)))
    if L<L0:return "empty"
    if c<=0:return
    best=None
    for theta in [Q(0),Q(1,100),Q(2,100),Q(3,100),Q(1,20),Q(1,12),Q(1,8)]:
        for index in (10,25,40,55,70,80,90):
            gamma=Q(index,100);res=1-gamma;A=K+res
            C=K-mh+res*(rl+theta)**2;B=rl+el-2*K-2*res*(rh+theta)
            minim=max(Q(0),min(qt,-B/(2*A)))
            if A*minim*minim+B*minim+C>=0:
                v=(rl*eu+res*theta*theta)/gamma
                if best is None or v<best:best=v
    if best is None:return
    if best<0:return "variance"
    rq=rl-qt
    eta=(upper_root(rq*rq+best)-rq)/2
    m=upper_root(best/(rl*rl+best));L=min(L,(1+m)/2)
    if L<L0:return "means"
    intr=mh-p0*K*(1-qt)
    pen=max(Q(0),L-c+max(y/b*intr,z/a*intr))
    dd=max(rl*(1-2*c),rh*(1-2*c))+2*eta*pen/p0
    if dd<0:return "deficit"
    gap_from_half=max(Q(0),L0-H,H-L)
    vw=Q(1,4)-gap_from_half**2-y/b*rl/2
    delta=Q(373,1000);aa=delta/a;vert=min(L,max(L0,aa/2))
    vw=min(vw,aa*vert-vert**2-(delta/b)*(y/b)*rl+(z/a)**2*(rh**2+best))
    if vw<0:return "covariance"
    cov=2*upper_root(vw*best)
    if L<H and rl*(1-2*L)-dd>cov:return "CUT-ALL"
    if L0>H and rl*(2*L0-1)>cov:return "CUT-ALL"
    csite=min(1,c)
    for tsite in (qt,max(qt,(qt+rl)/2),max(qt,rl),max(qt,rl-Q(1,100)),max(qt,rl+Q(1,100))):
        diff=rh-tsite
        above=(diff+upper_root(diff*diff+best))/2
        if dd<rl-2*tsite*L-2*(1-csite)*above:return "anchor_site"
        alpha0=y/b
        hshort=(upper_root((rl-tsite)**2+best)-(rl-tsite))/2
        law=tsite*L+max((1-csite)*(rh-tsite),(1-csite)*(rl-tsite))
        law+=max(0,1-csite-alpha0*tsite)*hshort+alpha0*(best+max(0,tsite-rl)**2)
        if rl-dd>2*law:return "anchor_cut_site"

    if joint_rows.wins(K,mh,rh+eu,rl,rh,q0,qt,delta/(2*y),y/b,delta/a,L,dd):return "site"
    E=delta*dd/(2*y);S=max(0,2*rl-12*E/rl)
    tau=upper_root(best)/rl
    B=min(m,tau*(tau+upper_root(tau*tau+Q(16,27)))/2)
    if m>0 and 2*L-1<=m:
        a0=2*L-1; t0=min(Q(1),max(Q(0),(m-a0)/(2*m)))
        B=min(B,a0+(m-a0)*t0-m*t0*t0)
    cost=b*delta*dd/(4*rl)+z*z*dd/2+b*(1-b)*(1+B-S)/4
    if a>=Q(3,8):env=a*kh/2
    else:env=max(3*a*a/2-5*a/4+Q(9,32),3*b*b/2-5*b/4+Q(9,32),a*kh/2)
    if cost<max(il,T+jl-env):return "two_roots"
    return None

def sign_first(T,I,lo,hi,il):
    n,w,bad=gate_v3.init_floor(T,I,hi,n=18000)
    counts={"preliminary":n-len(bad)}
    for sa,sb,sm in bad:
        a,b,m=Q(sa),Q(sb),Q(sm);todo=[(a,b,4*T,m,0)]
        while todo:
            a1,b1,l,u,n=todo.pop();key=sign_region(T,I,lo,hi,il,a1,b1,l,u)
            if key:counts[key]=counts.get(key,0)+1;continue
            if n==30:raise ValueError(("negative sigma unresolved",a1,b1,l,u))
            if 7*(b1-a1)>u-l:
                z=(a1+b1)/2;todo.extend([(a1,z,l,u,n+1),(z,b1,l,u,n+1)])
            else:
                mid=(l+u)/2;todo.extend([(a1,b1,l,mid,n+1),(a1,b1,mid,u,n+1)])
    return counts
if __name__=="__main__":
    print(sign_first(*(Q(z) for z in sys.argv[1:])))

