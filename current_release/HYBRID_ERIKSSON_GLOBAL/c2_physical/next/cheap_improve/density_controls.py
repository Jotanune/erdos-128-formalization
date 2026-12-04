import os
for v in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","MKL_NUM_THREADS"):os.environ[v]="1"
import itertools,json
from fractions import Fraction as Q
from pathlib import Path
from physical_controls import named
here=Path(__file__).parent
def mincuts(a,w):
    n=len(w);s=1<<n
    deg=[sum(a[v][z]*w[v]*w[z] for z in range(n)) for v in range(n)]
    cut=[0]*s
    for p in range(1,s//2):
        j=p&-p;v=j.bit_length()-1; q=p-j
        cut[p]=cut[q]+deg[v]-2*sum(w[z]*w[v]*a[v][z] for z in range(n) if q>>z&1)
    target=max(cut)
    return [[v for v in range(n) if mask>>v&1] for mask in range(s//2) if cut[mask]==target][:3]
def test(a,w,xset):
    n=len(w);w=[Q(v,sum(w)) for v in w];X=set(xset);Y=set(range(n))-X
    x=sum(w[v] for v in X);y=1-x
    if y<x:X,Y=Y,X;x,y=y,x
    if x==0 or y==0:return
    q=lambda f:sum(w[v]*f(v) for v in Y)/y
    p=lambda f:sum(w[v]*f(v) for v in X)/x
    d={v:q(lambda z:a[v][z]) for v in Y};W={v:p(lambda b:a[b][v]) for v in Y}
    r=q(lambda v:d[v]);L=q(lambda v:W[v]);DD=r-2*q(lambda v:d[v]*W[v])
    if not r:return
    assert all(w[v]==0 or y*d[v]<=x*W[v] for v in Y)
    tau=lambda f:q(lambda v:d[v]*f(v))/r
    V=q(lambda v:(d[v]-r)**2);wvar=q(lambda v:(W[v]-L)**2)
    M=lambda v:2*W[v]-1
    zero=L*(1-L)-y/x*(r+DD)/2-wvar
    assert zero>=0 and (r*(1-2*L)-DD)**2<=4*V*wvar
    h=tau(lambda v:M(v)**2);n2=q(lambda v:M(v)**2)
    assert n2<=1-2*y/x*(r+DD)
    assert 4*(h-n2)**2*r*r<=V
    m={b:q(lambda v:2*a[b][v]-1) for b in X};top=max(0,max(m.values()));ma=2*L-1
    th={b:tau(lambda v:(2*a[b][v]-1)*M(v)) for b in X}
    assert p(lambda b:th[b])==h
    assert all(th[b]**2<=h for b in X)
    B=p(lambda b:m[b]*(1-th[b]));n=B-ma+top*h
    assert n<=0 or n*n<=(top-ma)**2*h
    return {"r":str(r),"coverage_variance_slack":str(zero),"total_bias":str(B),"h":str(h)}
if __name__=="__main__":
    out=[]
    for name,a in named().items():
        n=len(a)
        for tag,w in [("uniform",[1]*n),("skew",[1+(3*i)%7 for i in range(n)]),("zeros",[(i+2)%5 for i in range(n)])]:
            for X in mincuts(a,w):
                z=test(a,w,X)
                if z:out.append(dict(graph=name,weights=tag,X=X,**z))
    assert len({z["graph"] for z in out})==6
    (here/"density_controls.json").write_text(json.dumps(out,indent=2))
    print(len(out),"minimum slack",min(Q(z["coverage_variance_slack"]) for z in out))

