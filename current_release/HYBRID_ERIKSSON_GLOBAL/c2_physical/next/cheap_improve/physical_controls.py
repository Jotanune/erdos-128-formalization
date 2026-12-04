from fractions import Fraction as F
import os
for v in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","MKL_NUM_THREADS"):os.environ[v]="1"
from pathlib import Path
import itertools,sys,json,time
D=Path(__file__).parent
sys.path.insert(0,str(D.parents[2]/"structural"))
from verify_structural import named,true_beta
def check(A,w,X,T):
    n=len(w);s=sum(w);w=[F(z,s) for z in w]
    Y=[i for i in range(n) if i not in X];X=list(X);x=sum(w[i] for i in X);y=1-x
    if y<x:X,Y=Y,X;x,y=y,x
    if not 0<x<F(1,2):return None
    k=F(1,2)-x;q=k/y;p=1-q;nu={v:w[v]/y for v in Y};pi={v:w[v]/x for v in X}
    en=lambda du:sum(du[i]*du[j]*A[i][j] for i,j in itertools.combinations(range(n),2))
    E=lambda du,f:sum(wei*f(v) for v,wei in du.items())
    d={v:E(nu,lambda z:A[v][z]) for v in Y};r=E(nu,lambda v:d[v]);mu=r/2
    if not r:return None
    u=sum(w[i]*w[j]*A[i][j] for i,j in itertools.combinations(X,2));j=r*y*y/2;c=(T-u)/(x*k)
    deg={v:nu[v]*d[v]/r for v in Y};assert sum(deg.values())==1
    W={v:E(pi,lambda b:A[b][v]) for v in Y};L=E(nu,lambda v:W[v]);sg=lambda b,v:2*A[b][v]-1
    mb={b:E(nu,lambda v:sg(b,v)) for b in X};cb={b:E(deg,lambda v:sg(b,v)) for b in X}
    assert max(cb.values())<=0
    var=E(nu,lambda v:(d[v]-r)**2);slacks=[];nlo=0
    pr=lambda v:E(nu,lambda z:A[v][z]*W[z])
    for v in Y:
        if d[v]>=q:
            du=[w[i] if i in X else w[i]*A[v][i]*q/d[v] for i in range(n)]
        else:
            nlo+=1;t=(q-d[v])/(1-d[v])
            du=[w[i] if i in X else w[i]*(A[v][i]+t*(1-A[v][i])) for i in range(n)]
        assert sum(du)==F(1,2) and all(0<=a<=b for a,b in zip(du,w)) and en(du)>=T
        gap=pr(v)-c*d[v]-max(0,q-d[v])/p*(c-L-y/x*(mu-p*4*T*(1-d[v])))
        assert gap>=0;slacks.append(gap)
    for b in X:
        if mb[b]>0:assert (r*r+var)*mb[b]**2<=var
    g={v:E(nu,lambda z:A[v][z]*E(pi,lambda b:1-A[b][v]-A[b][z])) for v in Y}
    D0=E(nu,lambda v:g[v]);D1=E(nu,lambda v:d[v]*g[v]);assert D0==r-2*E(nu,lambda v:d[v]*W[v])
    if D1>=r*D0:assert (D1-r*D0)**2<=var*D1
    J=lambda v,z:E(pi,lambda b:sg(b,v)*sg(b,z))
    corr=E(deg,lambda v:E(nu,lambda z:J(v,z)**2))
    assert corr*r>=2*(r*r+var)-12*D1
    bias=E(pi,lambda b:mb[b]*(1-E(deg,lambda v:sg(b,v)*(2*W[v]-1))))
    assert bias<=max(0,max(mb.values()))
    mu={v:2*W[v]-1 for v in Y}
    theta={b:1-E(deg,lambda v:sg(b,v)*mu[v]) for b in X}
    N={v:E(pi,lambda b:theta[b]*sg(b,v)) for v in Y}
    hs=E(deg,lambda v:N[v]**2)
    assert hs<=F(4,27)
    n2=E(nu,lambda v:N[v]**2);assert abs(n2-hs)**2*r*r<=var*n2
    if bias>0:assert bias*bias*r*r<=var*n2
    costs=[F(0)]*3
    for b,v in itertools.product(X,Y):
        C={z:sg(b,z) for z in Y}|{a:-sg(a,v)*sg(b,v) for a in X}
        prob=pi[b]*deg[v]
        for ix,(V,Z,den) in enumerate(((X,X,2),(Y,Y,2),(X,Y,1))):
            costs[ix]+=prob*sum(w[i]*w[j]*A[i][j]*(C[i]==C[j]) for i in V for j in Z)/den
    assert costs[0]<=x*x*D0/(2*r) and costs[1]==y*y*D0/2 and costs[2]==x*y*(1+bias-corr)/4
    return dict(roots=len(X)*len(Y),low=nlo,high=len(Y)-nlo,anchored_min_slack=str(min(slacks)),expected_second_cut=str(sum(costs)),variance=str(var),D=str(D0),corr_floor_slack=str(corr-2*r-2*var/r+12*D1/r))
def main():
    start=time.monotonic();tests=[]
    for name,A in named().items():
        n=len(A)
        for setting,w in [("uniform",[1]*n),("skew",[1+(3*i)%7 for i in range(n)]),("zeros",[i%4 for i in range(n)])]:
            T=true_beta(A,w)
            for X in ([i for i in range(n) if i%2==0],list(range(1,n//2+1)),[0,1],[n-2,n-1]):
                r=check(A,w,X,T)
                if r:tests.append(dict(graph=name,weights=setting,X=X,**r))
    doc=dict(cuts=len(tests),low_sites=sum(z["low"] for z in tests),high_sites=sum(z["high"] for z in tests),two_root_assignments=sum(z["roots"] for z in tests),results=tests,seconds=time.monotonic()-start)
    (D/"physical_controls.json").write_text(json.dumps(doc,indent=2),encoding="utf-8")
    print(doc["cuts"],doc["low_sites"],doc["high_sites"],doc["two_root_assignments"],doc["seconds"])
if __name__=="__main__":main()


