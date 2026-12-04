import os
for v in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","MKL_NUM_THREADS"):os.environ[v]="3"
from r2_multimode_sdp import *
from r2_search import digest
import zipfile,io
def exact_sdp(row,keep=False):
    A,w=arrays(row);n=len(w);N=sum(row["units"]);units=row["units"];S=10**7
    rng=np.random.default_rng(128789)
    start=time.perf_counter();X,Y,a=sdp(A,w,rng);C=A*w[:,None]*w[None,:]/2;mass=C.sum()
    # Restrict the elliptope to the column space of an explicit primal candidate.
    if 26<n<=100 or (n>24 and a["method"]=="projector" and n<=100):
        v,B=eigh(X);Y=B[:,v>1e-8]*np.sqrt(v[v>1e-8])
        Y=Y/np.linalg.norm(Y,axis=1)[:,None]
        if Y.shape[1]<=22:
            Z=cp.Variable((Y.shape[1],Y.shape[1]),symmetric=True)
            constraints=[Z>>0,cp.sum(cp.multiply(Y@Z,Y),axis=1)==1]
            prob=cp.Problem(cp.Minimize(cp.sum(cp.multiply(Y.T@C@Y,Z))),constraints)
            try:
                with warnings.catch_warnings():
                    warnings.simplefilter("ignore");prob.solve(solver="CLARABEL",canon_backend="SCIPY",time_limit=.18,max_threads=1)
            except cp.error.SolverError:
                d=np.sum((C@Y)*Y,axis=1);v=eigh(C-np.diag(d),eigvals_only=True)
                t=cp.Variable();cp.Problem(cp.Maximize(t),[t<=v]).solve(solver="CLARABEL",canon_backend="SCIPY",max_threads=1)
                a["method"]+="+Clarabel-dual-line"
            if Z.value is not None:
                X,Y,_,_=scaled(C,Y@Z.value@Y.T);a["method"]+="+Clarabel-face"
        else:
            # One-dimensional dual line y+t1, reduced by diagonalising the slack.
            d=np.sum((C@Y)*Y,axis=1);v=eigh(C-np.diag(d),eigvals_only=True)
            t=cp.Variable();cp.Problem(cp.Maximize(t),[t<=v]).solve(solver="CLARABEL",canon_backend="SCIPY",max_threads=1)
            a["method"]+="+Clarabel-dual-line"
    elapsed=time.perf_counter()-start
    # Primal rational Gram: truncate rows toward zero, complete each row with a private orthogonal coordinate.
    Y=Y/np.linalg.norm(Y,axis=1,keepdims=True)
    Fp=np.trunc(Y*S*(1-1e-13)).astype(np.int64)
    assert np.max((Fp*Fp).sum(axis=1))<=S*S
    G=Fp@Fp.T
    i,j=np.nonzero(np.triu(A));cs=2*N*N
    numerator=sum(units[p]*units[q]*(S*S+int(G[p,q])) for p,q in zip(i,j))
    upper=F(numerator,N*N*S*S)
    # Construct rational diagonal dual from a trial square root, paying the full residual row sum.
    d=np.sum((C@Y)*Y,axis=1);ev,V=eigh(C-np.diag(d));ev=np.maximum(ev,0);H=np.rint((V*np.sqrt(ev))*S).astype(np.int64)
    Hprod=H@H.T;den=cs*S*S
    # C has diagonal 0; residual off-diagonal numerators all have common denominator.
    damage=[0]*n
    for p in range(n):
        for q in range(p):
            k=abs((units[p]*units[q]*S*S if A[p,q] else 0)-int(Hprod[p,q])*cs)
            damage[p]+=k;damage[q]+=k
    edge=sum(units[p]*units[q] for p,q in zip(i,j))
    lower=max(F(0),F(edge,N*N)+F(-int(np.trace(Hprod))*cs-sum(damage),den))
    assert lower<=upper and elapsed<1.,(row["name"],elapsed)
    if keep:
        name=digest(row)
        with io.BytesIO() as buf:
            np.savez_compressed(buf,P=Fp,H=H)
            with zipfile.ZipFile(P/"r2_gram_witnesses.zip","a",compression=zipfile.ZIP_STORED) as z:
                if name not in z.namelist():z.writestr(name,buf.getvalue())
    return dict(id=digest(row),name=row["name"],lo=str(lower),hi=str(upper),method=a["method"],solver_seconds=elapsed)
if __name__=="__main__":
    raw=[json.loads(l) for l in (P/"r2_search.jsonl").read_text().splitlines()]
    orig=oldrows()+[v["row"] for v in read("r2_holdout.json").values()]
    fp=P/"r2_sdp_bounds.jsonl";done={json.loads(l)["id"] for l in fp.read_text().splitlines()} if fp.exists() else set()
    for r,keep in [(r,True) for r in orig]+[(t["row"],False) for t in raw]:
        if digest(r) in done:continue
        append(fp.name,exact_sdp(r,keep));done.add(digest(r))
