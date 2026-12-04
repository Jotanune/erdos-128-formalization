"""A small conic separation oracle. Only its rounded ordinary Gram directions can enter a certificate."""
import os
for opt in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","MKL_NUM_THREADS"):os.environ[opt]="3"
from c5_floor import *
import numpy as np,clarabel
from scipy import sparse
import math
def propose(p,base,l,h,b,I):
    bb=dict(base);q=slabs.repo()[-1];counts=np.asarray(q["counts"]);edges=np.asarray(q["edges"])
    for k in range(38):
        pair=np.stack((edges[:,k],counts[:,k]),axis=1)
        bb[("lower",k)]=(pair,(F(1),-l),28);bb[("upper",k)]=(pair,(-F(1),h),28)
    rows=np.stack([a.astype(float)@np.array(c,float)/den for a,c,den in bb.values()])
    rows/=np.maximum(abs(rows).max(axis=1),1e-18)[:,None]
    pts=rows@p;non=[i for i,key in enumerate(bb) if not key[0].startswith("gram_")]
    near=sorted(set(np.argsort(pts)[:510])|set(sorted(non,key=lambda j:pts[j])[:180]))
    mats=[sparse.csr_matrix(np.r_[np.ones(410),0][None,:]),sparse.hstack((-sparse.eye(410),np.zeros((410,1)))),
          sparse.hstack((-sparse.csr_matrix(rows[near]),np.ones((len(near),1))))]
    rhs=[np.ones(1),np.zeros(410),np.zeros(len(near))];cones=[clarabel.ZeroConeT(1),clarabel.NonnegativeConeT(410),clarabel.NonnegativeConeT(len(near))]
    blocks=[];shapes=[]
    for (t,idx),A in slabs.repo()[0].items():
        n=math.isqrt(A.shape[1]);M=np.asarray(p@A).reshape(n,n);ev,V=np.linalg.eigh((M+M.T)/2)
        d=min(4,n);U=V[:,:d].T
        a,c=np.triu_indices(d);order=np.lexsort((a,c));a,c=a[order],c[order]
        product=U[a,:,None]*U[c,None,:]
        Q=np.asarray(A@product.reshape(len(a),-1).T)/40320
        sc=max(abs(Q).max(),1e-12);Q=Q*np.where(a==c,1,np.sqrt(2.))[None,:]/sc
        mats.append(sparse.hstack((-sparse.csr_matrix(Q.T),(a==c).astype(float)[:,None])))
        cones.append(clarabel.PSDTriangleConeT(d));rhs.append(np.zeros(len(a)));blocks.append((t,idx,U,a,c));shapes.append(d)
    pars=clarabel.DefaultSettings();pars.verbose=False;pars.max_threads=1;pars.time_limit=45;pars.max_iter=50
    pars.tol_feas=2e-8;pars.tol_gap_abs=2e-8;pars.chordal_decomposition_enable=False
    A=sparse.vstack(mats,format="csc");q=np.r_[np.zeros(410),-1.]
    start=time.monotonic();solver=clarabel.DefaultSolver(sparse.csc_matrix((411,411)),q,A,np.concatenate(rhs),cones,pars);ans=solver.solve()
    z=np.asarray(ans.z);off=411+len(near);directions=[];weight=[]
    for t,idx,U,a,c in blocks:
        n=len(U);m=len(a);W=np.zeros((n,n));W[a,c]=z[off:off+m]/np.where(a==c,1,np.sqrt(2.));W[c,a]=W[a,c];off+=m
        ev,V=np.linalg.eigh(W)
        for e,w in zip(ev,V.T):
            if e<max(2e-9,1e-6*max(ev)):continue
            u=w@U;u/=np.linalg.norm(u);v=np.rint(u*100000).astype(np.int64)
            if v[np.flatnonzero(v)[0]]<0:v=-v
            directions.append(["gram_"+str(t)+"_"+str(idx),["1"],v.tolist()]);weight.append(float(e))
    assert off==len(z)
    order=np.argsort(weight)[::-1][:90];directions=[directions[j] for j in order]
    return directions,dict(status=str(ans.status),seconds=time.monotonic()-start,normalized_slack=ans.x[-1],linear=len(near),block_dims=shapes,generated=len(directions),primal_residual=ans.r_prim,dual_residual=ans.r_dual)
def test(tag,b,l,h,I):
    slabs.oldfetch_c4=slabs.fetch;slabs.fetch=cw.imported
    base=floor_catalog(b,h,I,slabs.catalog)
    for k in cw.extra_names():
        try:_,a,d=cw.regenerate(k,b,l,h)
        except ValueError:continue
        base[(k,)]=(a[:,None],(F(1),),d)
    p=np.load(ROOT/(tag+"_primal.npz"))["primal"];directions,log=propose(p,base,l,h,b,I)
    put(ROOT/(tag+"_compressed_gram.json"),dict(directions=directions,solver=log));print(log,flush=True)
if __name__=="__main__":test(sys.argv[1],*(F(z) for z in sys.argv[2:]))
