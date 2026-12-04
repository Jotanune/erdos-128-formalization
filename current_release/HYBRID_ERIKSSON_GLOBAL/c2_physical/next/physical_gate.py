"""Exact pointwise two-arm gate on every oriented cut, signed transfers and both polynomial envelopes."""
import os
for key in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","MKL_NUM_THREADS"): os.environ[key]="1"
import itertools,math,json,time,sys
from pathlib import Path
from fractions import Fraction as Q
D=Path(__file__).resolve().parent
sys.path.insert(0,str(D.parents[1]/"structural"))
from verify_structural import named,true_beta
from audit_rows import coefficient_settings
V=[(-1,0),(0,1),(1,0),(1,-2),(0,-3),(-1,-2),(0,0)]
def gate(A,u,rules):
    n=len(A);N=sum(u);edges=sum(u[i]*u[j]*A[i][j] for i,j in itertools.combinations(range(n),2))
    b=true_beta(A,u);p=Q(edges,N*N);H=max(p,Q(3197,20000));L=min(p,Q(1243,10000))
    assert 4*b<=p and 4*b<=L
    B,T=b.denominator,b.numerator;den=B*N**4;degs=[sum(u[j]*A[v][j] for j in range(n)) for v in range(n)]
    mass=[0]*(1<<n);cut=mass[:];form=mass[:];worst=None
    pairdata={}
    for name in rules:
        _,_,_,co=coefficient_settings(name,b,L,H)
        cden=math.lcm(*(q.denominator for q in co))
        ns=[int(z*cden) for z in co];a,k=ns[4]//cden,ns[6]//cden
        pairdata[name]=(ns,cden,a,k)
    rowmin={};gapmin={}
    for m in range(1<<n):
        if m:
            v=m&-m;i=v.bit_length()-1;pre=m^v
            same=sum(u[j]*A[i][j] for j in range(n) if pre>>j&1)
            mass[m]=mass[pre]+u[i];form[m]=form[pre]+u[i]*degs[i]
            cut[m]=cut[pre]+u[i]*(degs[i]-2*same)
        S=2*mass[m]-N;delta=form[m]-edges;I=edges-cut[m]
        F=I*B*N*N+abs(S)*N*(edges*B-4*T*N*N)-2*T*N*N*(N*N+S*S)
        R=delta*N-S*edges
        for a,k in V:
            z=F+B*(a*N+k*S)*R
            assert z>=0
            worst=z if worst is None else min(worst,z)
        prim=[N**4,edges*N*N,I*N*N,S*S*N*N,delta*N*N,S*edges*N,S*delta*N,S*S*edges]
        for name,(co,d,a,k) in pairdata.items():
            value=sum(c*v for c,v in zip(co,prim))
            gap=value*B-d*(F+B*(a*N+k*S)*R)
            assert gap>=0 and value>=0,(name,gap,value)
            rowmin[name]=min(rowmin.get(name,value),value)
            gapmin[name]=min(gapmin.get(name,gap),gap)
    return dict(beta=str(b),P=str(p),weights=u,P_envelope=[str(L),str(H)],in_published_band=Q(1243,10000)<=p<=Q(3197,20000),oriented_cuts=1<<n,physical_min=str(Q(worst,den)),envelope_min=str(min(Q(z,pairdata[s][1]*N**4) for s,z in rowmin.items())),envelope_minus_physical_min=str(min(Q(z,B*pairdata[s][1]*N**4) for s,z in gapmin.items())))
def main():
    start=time.monotonic();tags=["c3w","c3w243"];rules={n for t in tags for n in json.loads((D/(t+"_independent_columns.json")).read_bytes())["rules"]}
    res={k:[gate(A,us,sorted(rules)) for us in ([1]*len(A),[9+(3*i+2)%5 for i in range(len(A))])] for k,A in named().items()}
    report=dict(method="Every labelled cut; physical beta recomputed by all pure subsets and one residual vertex. Tests use actual beta, widening the band only when necessary.",orientations=sum(u["oriented_cuts"] for rs in res.values() for u in rs),physical_affine_prices=len(V),rules=len(rules),examples=res,seconds=time.monotonic()-start)
    (D/"twoarms_physical_receipt.json").write_text(json.dumps(report,indent=2),encoding="utf-8")
    print(report["orientations"],report["rules"],report["seconds"])
if __name__=="__main__":main()

