"""Check the cap, tilted quadratic budget and site-price evaluation on six real finite graphs."""
import os
for v in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","MKL_NUM_THREADS"):os.environ[v]="1"
import itertools,math,json,sys
from fractions import Fraction as Q
from pathlib import Path
here=Path(__file__).parent.resolve()
sys.path.insert(0,str(here.parent))
from density_controls import mincuts
from physical_controls import named,true_beta
from joint_rows import quad,proposals
from joint_check import below
delta=Q(373,1000)
def check(G,hw,xset,T):
    n=len(hw);s=sum(hw);weights=[Q(w,s) for w in hw];X=set(xset);Y=set(range(n))-X
    x=sum(weights[v] for v in X);y=1-x
    if y<x:X,Y=Y,X;x,y=y,x
    if x==0 or x==Q(1,2):return
    p=lambda f:sum(weights[b]*f(b) for b in X)/x
    q=lambda f:sum(weights[v]*f(v) for v in Y)/y
    t=(Q(1,2)-x)/y;K=4*T
    d={v:q(lambda z:G[v][z]) for v in Y};W={v:p(lambda b:G[b][v]) for v in Y}
    e={v:q(lambda z:G[v][z]*d[z]) for v in Y};r=q(lambda v:d[v]);L=q(lambda v:W[v]);mu=r/2
    if r==0:return
    ss=(mu-T/y**2)/t;V=q(lambda v:(d[v]-r)**2);a=y/x;u=delta/x;dmax=delta/(2*y)
    assert all(weights[v]==0 or a*d[v]<=W[v]<=u-a*d[v] for v in Y)
    dd=r-2*q(lambda v:d[v]*W[v]);vw=q(lambda v:(W[v]-L)**2)
    assert vw<=u*L-L*L-u*a*r+a*a*(r*r+V)
    assert all(e[v]<=(mu-K*(1-d[v])**2 if d[v]<=t else ss*d[v]) for v in Y)
    g={v:q(lambda z:G[v][z]*(1-W[v]-W[z])) for v in Y}
    E=q(lambda v:d[v]*g[v]);assert dd==q(lambda v:g[v]) and all(g[v]>=0 for v in Y)
    assert E<=dmax*dd
    Db={b:q(lambda v:q(lambda z:G[v][z]*(1-G[b][v]-G[b][z]))) for b in X}
    norm=p(lambda b:Db[b]*p(lambda z:G[b][z]))
    assert norm<=delta*dd/(2*x)
    from certify import upper_root
    M={v:2*W[v]-1 for v in Y}
    tau=lambda f:q(lambda v:d[v]*f(v))/r
    H=tau(lambda v:M[v]**2)
    second=1+4*(u-1)*L-4*u*a*r+4*a*a*(r*r+V)
    assert q(lambda v:M[v]**2)<=second
    assert H<=second+upper_root(V)/(2*r)
    m_b=lambda b:q(lambda v:2*G[b][v]-1)
    theta=lambda b:tau(lambda v:(2*G[b][v]-1)*M[v])
    B=p(lambda b:m_b(b)*(1-theta(b)))
    z=upper_root(V)/r
    bound=z*(z+upper_root(z*z+Q(16,27)))/2-(1-upper_root(H))*dd/r
    assert B<=bound
    charge=max(Q(0),1-a*r)**2/(4*a)+a*upper_root(V)/2
    assert all(weights[v]==0 or g[v]<=charge for v in Y), (x,r,charge,g,weights)
    assert E<=r*dd+upper_root(V*charge*dd)
    active=0;worst=None
    for theta,b,ell in proposals(r):
        pays=[]
        for high,positive in itertools.product((False,True),repeat=2):
            lo=max(Q(0),t if high else 0,theta if positive else 0)
            hi=min(dmax,dmax if high else t,dmax if positive else theta)
            if lo>hi:continue
            def H(z):
                top=(u-a*z) if positive else a*z
                bound=ss*z if high else mu-K*(1-z)**2
                return (z-theta)*top+ell*(bound-z*z)-b*(z-r)
            v=(lo+hi)/2
            if lo==hi:pay=H(v)
            else:
                curvature=2*(H(lo)+H(hi)-2*H(v))/(hi-lo)**2
                slope=(H(hi)-H(lo))/(hi-lo)-curvature*(hi+lo)
                pay=quad(curvature,slope,H(lo)-curvature*lo*lo-slope*lo,lo,hi)
                assert below(lo,hi,H,pay+Q(1,10**18))
            pays.append(pay)
        bound=theta*L+max(pays);slack=bound-q(lambda v:d[v]*W[v])
        assert slack>=0
        worst=slack if worst is None else min(worst,slack);active+=1
    return {"T":str(T),"x":str(x),"r":str(r),"min_joint_slack":str(worst),"price_tests":active,"degree_charge_slack":str(dmax*dd-E)}
out=[]
for name,source in named().items():
    n=len(source)
    for tag,base in [("uniform",[1]*n),("skew",[1+(3*i)%7 for i in range(n)]),("zeros",[(i+2)%5 for i in range(n)])]:
        maxdegree=max(sum(base[j]*source[i][j] for j in range(n)) for i in range(n))
        isolated=max(0,math.ceil(maxdegree/delta)-sum(base))
        G=[list(row)+[0] for row in source]+[[0]*(n+1)] if isolated else source
        w=base+[isolated] if isolated else base
        assert Q(maxdegree,sum(w))<=delta
        T=true_beta(G,w)
        for X in mincuts(G,w):
            c=check(G,w,X,T)
            if c:out.append(dict(graph=name,weights=tag,extra_isolate_weight=isolated,**c))
assert len({r["graph"] for r in out})==6
(here/"site_physical_controls_v9.json").write_text(json.dumps(out,indent=2))
print(len(out),"cuts",sum(w["price_tests"] for w in out),"joint rows","min",min(Q(w["min_joint_slack"]) for w in out))

