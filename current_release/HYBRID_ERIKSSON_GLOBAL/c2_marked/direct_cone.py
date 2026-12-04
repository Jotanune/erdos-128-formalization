"""Recover exact positive portfolios directly from a small projected conic dual and reprice them."""
import os
for opt in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","MKL_NUM_THREADS"):os.environ[opt]="3"
from fractions import Fraction as F
import math,sys,time,itertools
import numpy as np
from scipy import sparse
import clarabel
import compact_search as master
from c5_window import slabs,ROOT,put,read

def conic_window(b,l,h,name,archive,initial_extra,separate,oracle,hard,steps,base):
    start=time.monotonic();base=dict(base);I=F(sys.argv[2]);seed=slabs.linprog.prior
    G,loc,ps,_,K,bridge=slabs.repo();ed,cn=np.array(bridge["edges"]),np.array(bridge["counts"])
    for k in range(38):
        pair=np.stack((ed[:,k],cn[:,k]),axis=1)
        base[("lower",k)]=(pair,(F(1),-l),28);base[("upper",k)]=(pair,(-F(1),h),28)
    history=[];best=None
    for attempt in range(3):
        labs=list(base);ar=np.stack([a.astype(float)@np.array(c,float)/d for a,c,d in base.values()]);scale=np.maximum(abs(ar).max(axis=1),1e-18)
        A=ar/scale[:,None];scores=A@seed
        isgram=np.array([k[0].startswith("gram_") for k in labs]);special=np.array([k[0].startswith(("HQ4_","S4P_","LIFT4_","B4S_")) for k in labs])
        near=sorted(set(np.flatnonzero(special))|set(np.flatnonzero(~isgram)[np.argsort(scores[~isgram])[:420+120*attempt]])|set(np.flatnonzero(isgram)[np.argsort(scores[isgram])[:250+120*attempt]]))
        norm=scale[near].copy()
        lin=ar[near]/norm[:,None]
        # Distinguish the constraints used for homogeneous feasibility from the purchase whose slack is maximized.
        margin=np.array([float(not labs[j][0].startswith(("gram_","HQ4_","S4P_","upper","lower"))) for j in near])
        mats=[sparse.csr_matrix(np.r_[np.ones(410),0.][None,:]),sparse.hstack((-sparse.eye(410),np.zeros((410,1)))),sparse.hstack((-sparse.csr_matrix(lin),margin[:,None]))]
        rhs=[np.ones(1),np.zeros(410),np.zeros(len(near))];cones=[clarabel.ZeroConeT(1),clarabel.NonnegativeConeT(410),clarabel.NonnegativeConeT(len(near))]
        blocks=[]
        for (t,idx),table in G.items():
            n=math.isqrt(table.shape[1]);W=np.asarray(seed@table).reshape(n,n);ev,V=np.linalg.eigh((W+W.T)/2)
            d=min(n,7+2*attempt);U=V[:,:d].T
            i,j=np.triu_indices(d);order=np.lexsort((i,j));i,j=i[order],j[order]
            vv=U[i,:,None]*U[j,None,:];matrix=np.asarray(table@vv.reshape(len(i),-1).T)/40320
            sc=max(abs(matrix).max(),1e-12);matrix=matrix*np.where(i==j,1,np.sqrt(2.))[None,:]/sc
            mats.append(sparse.hstack((-sparse.csr_matrix(matrix.T),np.zeros((len(i),1)))))
            rhs.append(np.zeros(len(i)));cones.append(clarabel.PSDTriangleConeT(d));blocks.append((t,idx,sc,U,i,j))
        pars=clarabel.DefaultSettings();pars.max_threads=1;pars.verbose=False;pars.time_limit=39;pars.max_iter=75
        pars.tol_gap_abs=1e-10;pars.tol_feas=1e-10;pars.tol_gap_rel=1e-10;pars.chordal_decomposition_enable=False
        Aall=sparse.vstack(mats,format="csc");q=np.r_[np.zeros(410),-1.]
        ans=clarabel.DefaultSolver(sparse.csc_matrix((411,411)),q,Aall,np.concatenate(rhs),cones,pars).solve()
        dual=np.asarray(ans.z);offset=411+len(near);terms=[]
        for k,raw,sc in zip(near,dual[411:offset],norm):
            if raw>0:terms.append((labs[k],float(raw/sc)))
        generated=[]
        for t,idx,sc,U,i,j in blocks:
            d=len(U);L=len(i);W=np.zeros((d,d));W[i,j]=dual[offset:offset+L]/np.where(i==j,1,np.sqrt(2.));W[j,i]=W[i,j];offset+=L
            eig,v=np.linalg.eigh(W)
            for lam,dir0 in zip(eig,v.T):
                if lam<=1e-16:continue
                vec=np.rint((dir0@U)*3000000).astype(np.int64)
                if vec[np.flatnonzero(vec)[0]]<0:vec=-vec
                key=("gram_"+str(t)+"_"+str(idx),"S",tuple(map(int,vec)),(F(1),))
                if key not in base:
                    flat=np.outer(vec,vec).ravel();base[key]=((G[t,idx]@flat)[:,None],(F(1),),40320)
                terms.append((key,float(lam/(sc*3000000**2))));generated.append(key)
        assert offset==len(dual)
        terms=[(k,w) for k,w in terms if math.isfinite(w) and w>0]
        if not terms:break
        def exact(terms):
            prices=np.zeros(410,dtype=object);active=[]
            for key,weight in terms:
                weight=F(str(weight));a,co,d=base[key];cd=math.lcm(*(z.denominator for z in co));v=np.array([int(z*cd) for z in co],dtype=object)
                prices+=a.astype(object)@v*(weight/(int(d)*cd));active.append([key,weight])
            return dict(b=b,lo=l,hi=h,minimum_cut_cost=I,rows=len(base),active_rows=active,exact=max(prices),columns=prices.tolist(),seconds=time.monotonic()-start)
        # Exact summation is reserved for a candidate whose floating host maximum approaches zero.
        value=sum(w*(base[k][0].astype(float)@np.array(base[k][1],float))/base[k][2] for k,w in terms)
        maximum=float(max(value));print("direct cone",attempt,str(ans.status),len(near),len(generated),round(time.monotonic()-start,1),maximum,flush=True)
        history.append(dict(status=str(ans.status),linear=len(near),directions=len(generated),max_float=maximum,slack=float(ans.x[-1])))
        put(ROOT/(name+"_direct.json"),history)
        if maximum < -1e-12:
            rec=exact(terms)
            if rec["exact"]<0:
                put(ROOT/(name+".json"),rec);return rec,archive
        # The cone also supplies an interior basis for a much smaller LP using priced rows only.
        order=np.argsort(np.asarray([abs(w)*max(abs(base[k][0].astype(float)@np.array(base[k][1],float)/base[k][2])) for k,w in terms]))[::-1]
        use={terms[j][0] for j in order[:600]};reduced={k:base[k] for k in use}
        from scipy.optimize import linprog as solve_lp
        rec={};old=slabs.store;solver=slabs.linprog
        def local(*a,**kw):
            opts=kw["options"];opts.update(time_limit=18,primal_feasibility_tolerance=1e-10,dual_feasibility_tolerance=1e-10);return solve_lp(*a,**kw)
        slabs.store=lambda n,r:rec.update(r);slabs.linprog=local
        try:slabs.solve(b,l,h,reduced,hard_gram=True)
        finally:slabs.store=old;slabs.linprog=solver
        if "exact" in rec:
            put(ROOT/(name+".json"),rec);return rec,archive
        seed=np.maximum(0,np.asarray(ans.x[:410]));seed/=sum(seed)
        for k,arr,d in separate(seed,attempt):base[(k,)]=(arr[:,None],(F(1),),d)
    return dict(best=history[-1]["max_float"] if history else None),archive
if __name__=="__main__":
    master.cw.solve_window=conic_window
    master.run(F(sys.argv[1]),F(sys.argv[2]),sys.argv[3],list(map(F,sys.argv[4:])))
