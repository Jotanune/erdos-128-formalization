"""Independent negative-sigma audit with exact interval products and a different mesh."""
import os
for v in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","MKL_NUM_THREADS"):os.environ[v]="1"
import joint_check
import check_v3
from independent import Q,Intv,iv,sqrtup
def test(T,I,lo,hi,il,X,U):
    K=4*T;Y=1-X;k=Q(1,2)-X
    M=U.b;N=-(3+4*K)*M**2+(1+3*K)*M-K
    assert 1+3*K-2*(3+4*K)*M>=0
    if N<0:return "pure"
    j=U*Y.sq();q=k/Y;p=1-q
    if j.a>I or j.a>((I+(hi/2-I)*q-T)/(1-q.sq())).b:return "price"
    r=2*U
    sigma=(X*j-T*Y)/(Y.sq()*k)
    if sigma.a>=0:return "sigma"
    s=Intv(sigma.a,min(Q(0),sigma.b));S=r+s
    c=(T-I+j)/(X*k)
    V=None
    for theta in [Q(0),Q(1,80),Q(1,40),Q(1,20),Q(1,12)]:
        for gamma in [Q(1,5),Q(2,5),Q(3,5),Q(4,5),Q(9,10)]:
            eta=1-gamma;A=K+eta;B=(S-2*K-2*eta*(r+theta)).a;C=(K-U+eta*(r+theta).sq()).a;t=q.b
            if (B>=0 and C>=0) or (2*A*t+B<=0 and C+B*t+A*t*t>=0) or (B*B<=4*A*C):
                trial=((r*s).b+eta*theta*theta)/gamma
                if V is None or trial<V:V=trial
    if V is None:return
    if V<0:return "variance"
    lmax=min((hi/2-il)/(X*Y).a,(1+sqrtup(V/(r.a*r.a+V)))/2)
    lmin=max(Q(0),(lo/2-I)/(X*Y).b)
    if lmin>lmax:return "mass"
    rq=r.a-q.b
    short=(sqrtup(rq*rq+V)-rq)/2
    cp=max(0,(lmax-c+(Y/X)*(U-p*K*p)).b)
    D=(r*(1-2*c)).b+2*short*cp/p.a
    if D<0:return "defect"
    vd=Q(1,4)-max(Q(0),lmin-Q(1,2),Q(1,2)-lmax)**2-(Y/X).a*r.a/2
    ux=iv(Q(373,1000))/X;rat=Y/X
    vd=min(vd,(ux.sq()/4-(Intv(lmin,lmax)-ux/2).sq()-ux*rat*r+rat.sq()*(r.sq()+V)).b)
    if vd<0:return "varianceW"
    if lmax<Q(1,2) and r.a*(1-2*lmax)-D>2*sqrtup(vd*V):return "CUT-ALL"
    if lmin>Q(1,2) and r.a*(2*lmin-1)>2*sqrtup(vd*V):return "CUT-ALL"
    for h in (q.b,max(q.b,(q.b+r.a)/2),max(q.b,r.a),max(q.b,r.a-Q(1,100)),max(q.b,r.a+Q(1,100))):
        bar=r.b-h;st=bar+sqrtup(bar**2+V)
        if r.a-D>2*h*lmax+max(0,1-c.a)*st:return "anchor_site"
        ratlo=(Y/X).a
        lower=r.a-h
        neg=(sqrtup(lower**2+V)-lower)/2
        coef=max(0,1-c.a)
        addition=max(0,coef-ratlo*h)*neg+ratlo*(V+max(0,h-r.a)**2)
        law=h*lmax+coef*(r.b-h)+addition
        if r.a-D>2*law:return "anchor_cut_site"

    if joint_check.rejects(K,U,S,r,q,Y,X,lmax,D,Q(373,1000)):return "site"
    E=D*Q(373,1000)/(2*Y.a)
    sr=max(0,2*r.a-12*E/r.a)
    z=sqrtup(V)/r.a
    bv=min(sqrtup(V/(r.a*r.a+V)),z*(z+sqrtup(z*z+Q(16,27)))/2)
    m=sqrtup(V/(r.a*r.a+V));a0=2*lmax-1
    if m>0 and a0<=m:
        qq=(m-a0)/(2*m)
        bv=min(bv,a0+(m-a0)*min(1,qq)-m*min(1,qq)**2)
    cap=X.b*Q(373,1000)*D/(4*r.a)+Y.b**2*D/2+(X*Y).b*(1+bv-sr)/4
    if X.a>=Q(3,8):env=(X*k/2).b
    else:env=max((3*X.sq()/2-5*X/4+Q(9,32)).b,(X*k/2).b)
    if cap<max(il,T+j.a-env):return "two_roots"

def sign_second(T,I,lo,hi,il):
    NN=16000;stats={}
    for j in range(NN//3,NN//2):
        a,b=max(Q(1,3),Q(j,NN)),Q(j+1,NN)
        if a>=b:continue
        X=Intv(a,b);Y=1-X;k=Q(1,2)-X;q=k/Y
        env=max([x*(Q(1,2)-x)/2 if x>=Q(3,8) else 3*x*x/2-5*x/4+Q(9,32) for x in [a,b]])
        jmax=min(I,I+env-T,((I+(hi/2-I)*q-T)/(1-q.sq())).b)
        M=min(jmax/Y.a**2,T/(X.a*Y.a));K=4*T
        if M<K:continue
        assert (1+3*K)-2*(3+4*K)*M>0
        N=((1+3*K)*M-K-(3+4*K)*M*M)/(1+K)
        if N<0:stats["pure"]=stats.get("pure",0)+1;continue
        nc=b*jmax-T*Y.a
        tilted=False
        if nc<0:
            s=nc/(Y.b**2*k.b)
            for u in (Q(1,500),Q(1,250),Q(1,100),Q(1,50)):
                low=N+u*(K-(1+2*K)*K)/(1+K)+u*u/(4*(1+K))
                if max(low,s*q.a+u*u/4)<0:tilted=True;break
        if tilted:stats["affine"]=stats.get("affine",0)+1;continue
        todo=[(X,Intv(K,M),0)]
        while todo:
            Z,U,depth=todo.pop();key=test(T,I,lo,hi,il,Z,U)
            if key:stats[key]=stats.get(key,0)+1;continue
            if depth==30:raise ValueError((Z,U))
            if 5*(Z.b-Z.a)>U.b-U.a:
                z=(Z.a+Z.b)/2;todo.extend([(Intv(Z.a,z),U,depth+1),(Intv(z,Z.b),U,depth+1)])
            else:
                z=(U.a+U.b)/2;todo.extend([(Z,Intv(U.a,z),depth+1),(Z,Intv(z,U.b),depth+1)])
    return stats
if __name__=="__main__":
    import sys
    print(sign_second(*(Q(z) for z in sys.argv[1:])))

