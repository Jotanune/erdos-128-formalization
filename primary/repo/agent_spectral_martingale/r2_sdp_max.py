import os
for v in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","MKL_NUM_THREADS"):os.environ[v]="3"
from r2_audit import *
from r2_multimode_sdp import sdp
def assess(row):
    A,w=arrays(row);n=len(w);i,j=np.nonzero(np.triu(A));U=row["units"];N=sum(U);rng=np.random.default_rng(12833)
    # Strictly decreasing one-site flips until a local minimum of uncut cost.
    for t in range(20):
        x=rng.choice([-1,1],size=n)
        for k in range(4*n):
            gain=x*w*(A@(w*x));idx=int(gain.argmax())
            if gain[idx]<1e-14:break
            x[idx]*=-1
        e=sum(U[a]*U[b] for a,b in zip(i,j) if x[a]==x[b])
        if 200*e<=7*N*N:
            return dict(sign=hex(sum(1<<int(k) for k in np.flatnonzero(x>0))))
    X,Y,_=sdp(A,w,rng);Y/=np.linalg.norm(Y,axis=1,keepdims=True)
    s=10**7;B=np.trunc(Y*s*(1-1e-13)).astype(np.int64)
    assert max(np.sum(B*B,axis=1))<=s*s
    assert 100*sum(U[a]*U[b]*(s*s+int(B[a]@B[b])) for a,b in zip(i,j))<=7*N*N*s*s
    return dict(scale=s,factor=B.tolist())
def graphmap():
    m={digest(r):r for r in oldrows()}
    for t in lines("r2_search.jsonl"):m[t["id"]]=t["row"]
    for k,t in read("r2_holdout.json").items():m[k]=t["row"]
    return m
def verify(m,cert):
    assert set(m)==set(cert)
    for k,c in cert.items():
        row=m[k];u=row["units"];N=sum(u);edges=row["edges"]
        if "sign" in c:
            b=int(c["sign"],16)
            assert 200*sum(u[i]*u[j] for i,j in edges if ((b>>i)^(b>>j))&1==0)<=7*N*N
        else:
            B=c["factor"];s=c["scale"];assert len(B)==len(u) and all(sum(v*v for v in x)<=s*s for x in B)
            assert 100*sum(u[i]*u[j]*(s*s+sum(x*y for x,y in zip(B[i],B[j]))) for i,j in edges)<=7*N*N*s*s
if __name__=="__main__":
    m=graphmap();fixed={r["name"]:r for r in oldrows()};cert={}
    for k,r in m.items():
        if k==digest(fixed["Higman_Sims"]):
            x=next(t["doubled_half"] for t in read("potential.json") if t["name"]=="Higman_Sims")
            cert[k]=dict(sign=hex(sum(1<<j for j,v in enumerate(x) if v)))
        else:cert[k]=assess(r)
    verify(m,cert)
    (P/"r2_max_witnesses.json").write_text(json.dumps(cert,separators=(",",":")))
    print("graphs",len(m),"Gram",sum("factor" in x for x in cert.values()))
