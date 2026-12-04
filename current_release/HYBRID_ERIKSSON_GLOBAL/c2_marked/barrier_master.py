"""An interior point working set for degenerate slab programs; exact prices remain the acceptance test."""
import os
for opt in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","MKL_NUM_THREADS"):os.environ[opt]="3"
import time,sys
from types import SimpleNamespace
import numpy as np
from scipy import sparse
import clarabel
import compact_search
from fractions import Fraction as F

class BarrierMaster:
    def __init__(self,prior):
        self.prior=prior;self.previous=None
    def __call__(self,c,**kw):
        start=time.monotonic();M=kw["A_ub"].tocsr()
        ns,dim=M.shape
        assert dim==411 and np.max(np.abs(kw["b_ub"]))==0
        order=np.argsort(-(M@np.r_[self.prior,0.]))
        chosen=set(order[:810]);chosen.update(range(ns-76,ns))
        if self.previous is not None:chosen.update(k for k in self.previous if k<ns-76)
        C=sparse.csr_matrix(kw["A_eq"])
        I=-sparse.eye(410,411,format="csr");last=None
        for step in range(7):
            ix=np.array(sorted(chosen),int)
            A=sparse.vstack([C,I,M[ix]],format="csc")
            opts=clarabel.DefaultSettings();opts.verbose=False;opts.max_threads=1
            opts.tol_gap_abs=1e-10;opts.tol_gap_rel=1e-10;opts.tol_feas=2e-10
            opts.reduced_tol_gap_abs=1e-8;opts.reduced_tol_feas=5e-8;opts.max_iter=105;opts.time_limit=36
            solver=clarabel.DefaultSolver(sparse.csc_matrix((dim,dim)),c,A,np.r_[1.,np.zeros(410+len(ix))],
                [clarabel.ZeroConeT(1),clarabel.NonnegativeConeT(410+len(ix))],opts)
            sol=solver.solve()
            if sol.x is None or sol.z is None:break
            x=np.array(sol.x);du=np.array(sol.z[411:])
            if not np.isfinite(x).all() or not np.isfinite(du).all():break
            delta=M@x;z=np.zeros(ns);z[ix]=-np.maximum(0,du)
            # Tiny interior weights can be dropped only for discovery; the rational verifier reprices the support.
            def ceiling(z):
                host=-(M[:,:410].T@(-z));return max(host)
            for ratio in (1e-8,1e-6,1e-5,1e-4):
                t=np.where(-z>=max(-z)*ratio,z,0)
                if ceiling(t)<=max(ceiling(z),-1e-10):z=t
            last=SimpleNamespace(success=True,x=x,ineqlin=SimpleNamespace(marginals=z,residual=-delta),message="interior working set with rational recount")
            best=ceiling(z)
            print("barrier",step,len(ix),str(sol.status),x[-1],float(best),float(max(delta)),round(time.monotonic()-start,1),flush=True)
            self.previous=list(ix[np.argsort(-du)[:360]])
            if best< -1e-10 or max(delta)<2e-9 or time.monotonic()-start>60:break
            fresh=[j for j in np.argsort(-delta) if j not in chosen and delta[j]>1e-9][:145]
            if not fresh:break
            chosen.update(fresh)
        if last is None:return SimpleNamespace(success=False,message="interior point failed")
        self.prior=np.maximum(last.x[:410],0);self.prior/=sum(self.prior)
        return last
if __name__=="__main__":
    compact_search.warm_simplex.WarmMaster=BarrierMaster
    compact_search.run(F(sys.argv[1]),F(sys.argv[2]),sys.argv[3],list(map(F,sys.argv[4:])),steps=6)
