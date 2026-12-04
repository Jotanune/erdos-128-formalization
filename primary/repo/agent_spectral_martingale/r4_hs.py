import os
for v in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","MKL_NUM_THREADS"):os.environ[v]="3"
from r4_balance import *
def verify(r,V,H,p):
    A,w=arrays(r);u=r["units"];N=sum(u);ix=[i for i in range(len(u)) if i!=p];a=np.array([u[i] for i in ix],dtype=object)
    ordered=sorted(range(len(a)),key=lambda i:a[i]);i,j=ordered[-2:];scale=10**12;gs=10**12
    R=V.astype(object)*(2*a[i]*a[j]);D=2*a[i]*a[j]*scale;diff=u[p]**2*scale-a@V.astype(object)@a
    R[i,j]+=diff;R[j,i]+=diff
    assert np.all(R.diagonal()==D) and a@R@a==D*u[p]**2 and np.all(R==R.T)
    J=H.astype(object);slack=gs**2*R-D*(J@J.T);assert np.all(2*slack.diagonal()>=np.abs(slack).sum(axis=1))
    C=(A[np.ix_(ix,ix)]-A[ix,p,None]-A[ix,p][None,:]).astype(int).astype(object)*np.outer(a,a)
    P0=F(sum(u[i]*u[j] for i,j in r["edges"]),N*N)
    hi=P0+F(int((C*R).sum()),2*N*N*int(D))
    lo=P0-F(4*sum(x*x for x in u),N*N)
    assert lo<=hi
    return lo,hi
def make(r):
    A,w=arrays(r);u=r["units"];p=int(np.argmax(w));ix=[k for k in range(len(w)) if k!=p]
    a=np.array([u[i] for i in ix],dtype=object);c=w[ix]/w[p];C=(A[np.ix_(ix,ix)]-A[ix,p,None]-A[ix,p][None,:])*w[ix,None]*w[None,ix]/2
    m=len(c);B=cp.Variable((m,m),symmetric=True);S=10**12;gs=10**12
    for margin,eps in [(5e-8,5e-9),(1e-7,1e-9),(3e-7,2e-10)]:
        prob=cp.Problem(cp.Minimize(cp.sum(cp.multiply(100*C,B))),[B>>margin*np.eye(m),cp.diag(B)==1,cp.sum(cp.multiply(np.outer(c,c),B))==1])
        with warnings.catch_warnings():
            warnings.simplefilter("ignore");prob.solve(solver="SCS",canon_backend="SCIPY",eps=eps,max_iters=16000)
        V=np.rint((B.value+B.value.T)/2*S).astype(np.int64);np.fill_diagonal(V,S)
        ex=np.argsort(np.asarray(a,dtype=np.int64));i,j=map(int,ex[-2:]);rem=int(u[p]**2*S-a@V.astype(object)@a)
        Z=V/S;Z[i,j]+=rem/(S*2*a[i]*a[j]);Z[j,i]=Z[i,j];v,Y=eigh(Z)
        if v[0]<=1e-10:continue
        H=np.rint(Y*np.sqrt(np.maximum(0,v-v[0]/2))*gs).astype(np.int64)
        try:lo,hi=verify(r,V,H,p)
        except AssertionError:continue
        if hi<=F(7,100):return lo,hi,V,H,p
    raise RuntimeError("no sufficiently sharp bound")
def main():
    out=[];rows=[t for t in read("r4_balance.json") if t["batch"]=="HS"]
    with zipfile.ZipFile(P/"r4_hs_factors.zip","w") as archive:
        for j,t in enumerate(rows):
            try:lo,hi,V,H,p=make(t["row"])
            except (RuntimeError,AssertionError) as err:
                out.append(dict(id=digest(t["row"]),error=str(err)));continue
            key=digest(t["row"]);buf=io.BytesIO();np.savez_compressed(buf,V=V,H=H,p=p);archive.writestr(key,buf.getvalue())
            out.append(dict(id=key,lo=str(lo),hi=str(hi)));print(j,float(hi),flush=True)
    (P/"r4_hs.json").write_text(json.dumps(out))
if __name__=="__main__":main()
