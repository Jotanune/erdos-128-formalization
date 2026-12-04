"""Independent exact interval verification: fixed dyadic x,z mesh, generic intervals, quadratic Bernstein positivity."""
import os
for v in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","MKL_NUM_THREADS"):os.environ[v]="1"
import math,sys,time,json
from fractions import Fraction as Q
from pathlib import Path
from dataclasses import dataclass
D=Path(__file__).parent
@dataclass(frozen=True)
class Intv:
    a:Q
    b:Q
    def __init__(self,a,b=None):object.__setattr__(self,"a",Q(a));object.__setattr__(self,"b",Q(a if b is None else b));assert self.a<=self.b
    def __add__(u,v):v=iv(v);return Intv(u.a+v.a,u.b+v.b)
    __radd__=__add__
    def __neg__(u):return Intv(-u.b,-u.a)
    def __sub__(u,v):return u+(-iv(v))
    def __rsub__(u,v):return iv(v)+(-u)
    def __mul__(u,v):
        v=iv(v);z=[a*b for a in (u.a,u.b) for b in (v.a,v.b)];return Intv(min(z),max(z))
    __rmul__=__mul__
    def __truediv__(u,v):
        v=iv(v);assert v.a>0;return u*Intv(1/v.b,1/v.a)
    def sq(u):return Intv(max(Q(0),u.a,-u.b)**2,max(u.a*u.a,u.b*u.b))
def iv(v):return v if isinstance(v,Intv) else Intv(v)
def sqrtup(q):
    assert q>=0;den=2**40
    a=math.isqrt(q.numerator*den**2//q.denominator)
    out=Q(a+1,den);assert out>0 and out*out>=q;return out
def bernstein(A,B,C,end):
    # Convex quadratic is bounded below by the middle Bernstein coefficient on each subinterval;
    # branches that do not contain the minimizer are certified by a monotone endpoint instead.
    def val(x):return A*x*x+B*x+C
    if B>=0:return C>=0
    if 2*A*end+B<=0:return val(end)>=0
    if 4*A*C<B*B:return False
    return True  # global completion of the square
def verify(T,nx=32768,ns=16):
    t0=Q(3,125);I=Q(1,25);x0=Q(2,5);K=4*T;delta=t0-T;M=Q(203,2000)
    # Exclude x<=3/8 via the scalar branch and certify sigma >=0 at x>3/8 by Taylor monotonicity.
    assert 0<delta<=Q(1,10000) and Q(9,16)*I<T and I/2<T
    H=lambda m:-(3+4*K)*m*m+(1+3*K)*m-K
    assert H(M)<0 and 1+3*K-2*(3+4*K)*M>0 and T>max(x*(I+3*x*x/2-5*x/4+Q(9,32)) for x in (Q(1,3),Q(3,8)))
    guards=0;worst=1;n=0;Cmin=1;pr=Q(3,8)
    for k in range(math.floor(pr*nx),nx//2):
        X=Intv(Q(k,nx),Q(k+1,nx));Y=1-X;KX=iv(Q(1,2))-X
        phi=iv(delta)-(X-x0).sq()*(X/2+Q(3,20))
        if phi.b<0:guards+=1;continue
        pos=Intv(max(Q(0),phi.a),phi.b);assert pos.b>=0 and KX.a>0
        Qv=KX/Y;pn=1-Qv
        psi=X*KX/2
        for f in range(ns):
            Z=Intv(Q(f,ns),Q(f+1,ns));lam=(Z*pos)/X
            j=iv(I)+psi-T-lam
            mu=j/Y.sq();mu=Intv(max(4*T,mu.a),min(M,mu.b))
            r=2*mu;sig=(1-Z)*pos/(Y.sq()*KX)
            pe=iv(Q(1,2))-lam/(X*KX);assert pe.a>0 and pn.a>0
            cvar=None
            for top in (95,90,85,80,75,70,65,60,55,50,45,40,35,30,25,20,15,10,5):
                c=Q(top,100);res=1-c
                B=(r+sig-2*K-2*res*r).a
                C=(K-mu+res*r.sq()).a
                if bernstein(K+res,B,C,Qv.b):cvar=c;break
            assert cvar is not None
            Cmin=min(Cmin,cvar)
            V=(r*sig).b/cvar;mv=sqrtup(V/(r.a*r.a+V));u=r.a-Qv.b;dlow=(sqrtup(u*u+V)-u)/2
            # Monotonicity in P and in (q-d)_+. All deltas are upper bounds here.
            extra=max(Q(0),(1+mv)/2-pe.a+(Y/X).b*(mu.b-pn.a*K*(1-Qv.b)))
            uncovered=max(Q(0),r.b*(1-2*pe.a)+2*dlow*extra/pn.a)
            importance=min(uncovered,(sqrtup(V)+sqrtup(V+4*r.b*uncovered))**2/4)
            corr=max(Q(0),2*r.a-12*importance/r.a)
            zeta=sqrtup(V)/r.a
            qb=min(mv,zeta*(zeta+sqrtup(zeta*zeta+Q(16,27)))/2)
            new=X.b**2*uncovered/(2*r.a)+Y.b**2*uncovered/2+(X*Y).b*(1+qb-corr)/4
            gap=I-lam.b-new
            assert gap>0,(str(X),str(Z),float(gap))
            worst=min(worst,gap);n+=1
    return dict(threshold=str(T),discount=str(delta),mesh=[nx,ns],excluded_shore_cells=guards,remaining_rectangles=n,
                minimum_inequality_gap=str(worst),display=float(worst),uniform_variance_coefficient=str(Cmin))
if __name__=="__main__":
    start=time.monotonic();z=verify(Q(sys.argv[1]),*(map(int,sys.argv[2:])));z["seconds"]=time.monotonic()-start
    (D/("independent_"+sys.argv[1].replace("/","d")+".json")).write_text(json.dumps(z,indent=2),encoding="utf-8")
    print(z["threshold"],z["remaining_rectangles"],z["display"],z["seconds"])


