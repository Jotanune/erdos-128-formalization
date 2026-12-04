from marked import *
import joint
from portfolio import cert_column,hparams,catalog,clip,domains
from scipy import sparse
from scipy.optimize import linprog
from functools import lru_cache

def inputs(key):
    cs=domains()[key];box=cs["box"];l6,A,bank=joint.columns6(key,cs,box)
    rg=dict(joint.r8(box));l8=list(rg);Z=np.stack([np.asarray(x,float) for x in rg.values()])
    # Only strictly positive scalings. Truncating a negative tail upward retains a necessary inequality.
    n6=np.maximum(np.max(A,axis=1),1e-18);n8=np.maximum(np.max(Z,axis=1),1e-18)
    Q=np.maximum(A/n6[:,None],-300);S=np.maximum(Z/n8[:,None],-300)
    return cs,box,l6,l8,bank,rg,n6,n8,Q,S

def solve(key,iterations,bandonly=False):
    st=time.monotonic();cs,b,l6,l8,bank,rg,n6,n8,Q,S=inputs(key)
    group,starts,B,sheets=tables()
    pair=read(HERE/("pair_"+key+".json"));q0=np.array(pair["plain8"],float)/pair["den8"];p0=np.array(pair["colored6"],float)/pair["den6"]
    mats=dict(YY=sheets[1],XY=sheets[3],XX=sheets[5],redpair=sheets[4]+sheets[5],edge=sheets[1]+sheets[3]+sheets[5])
    caps=bounds(key)
    # Include marked six-site matches as scaling indicators for the new independent pair.
    with gzip.open(ARCH/"round3_base.pkl.gz","rb") as f:gr=pickle.load(f)["graphs"]
    flags=[]
    for i,(adj,col) in enumerate(gr):
        ed=lambda a,b:bool(adj[a]&(1<<b))
        matches=[a for a in itertools.combinations(range(6),4) if all(sum(ed(k,j) for j in a)==1 for k in a)]
        flags.append([int(bool(matches)),int(any(all(col[k]==0 for k in a) for a in matches)),int(any(all(col[k]==1 for k in a) for a in matches)),int(any(sum(col[k] for k in a)==2 for a in matches))])
    flags=np.array(flags,dtype=np.int64).T
    anchor=[np.ones(1031,dtype=np.int64),*(x for x in flags),(p0==0).astype(np.int64)]
    exsrc={};exnorm={};ex={}
    for tag,(lo,hi) in caps.items():
        for j,gamma in enumerate((lo,hi)):
            for idx,a in enumerate(anchor):
                key3=(tag,j,idx);sigma=(1 if j==0 else -1)
                row=sigma*((mats[tag]@a).astype(float)-float(gamma)*(B@a))/28
                norm=max(np.max(row),np.max(abs(row))*.01,1e-13)
                ex[key3]=np.maximum(row/norm,-300);exsrc[key3]=(sigma,gamma,a);exnorm[key3]=norm
    tags=list(ex);Z8=np.stack([ex[k] for k in tags]);nbase=len(bank)
    active6=list(dict.fromkeys([*range(nbase),*map(int,np.argsort(Q@p0)[:32])]))
    active8=list(range(len(l8)));activeM=list(range(len(tags)))
    rrng=np.random.default_rng(20261204)
    cols=set(map(int,starts));cols.update(map(int,rrng.choice(len(group),300,replace=False)))
    trace=[];matches=0
    for it in range(iterations):
        cols0=np.array(sorted(cols));BB=B[cols0]
        LP6=(BB@Q[active6].T)/28;LP8=S[np.ix_(active8,group[cols0])].T;LPm=Z8[np.ix_(activeM,cols0)].T
        a=np.column_stack([LP6,LP8,LPm]);m=a.shape[1]
        sol=linprog(np.r_[np.zeros(m),1.],A_ub=sparse.hstack([sparse.csr_matrix(a),-np.ones((len(a),1))]),b_ub=np.zeros(len(a)),A_eq=np.r_[np.ones(m),0][None,:],b_eq=[1.],bounds=[(0,None)]*m+[(None,None)],method="highs-ds",options={"threads":1,"time_limit":25,"primal_feasibility_tolerance":1e-9,"dual_feasibility_tolerance":1e-9})
        if not sol.success:trace.append(dict(status=sol.message,it=it));break
        wt=np.maximum(sol.x[:-1],0.);a6=len(active6);a8=len(active8);u=wt[:a6];v=wt[a6:a6+a8];z=wt[a6+a8:]
        upper=B@(u@Q[active6])/28+(v@S[active8])[group]+z@Z8[activeM];maximum=float(upper.max());pr=np.maximum(0,-sol.ineqlin.marginals)
        pr=pr/pr.sum();phi=np.asarray(BB.T@pr).ravel()/28;scores6=Q@phi
        trace.append(dict(it=it,ub=maximum,restricted=sol.fun,cols=len(cols0),rows=m,min_six=float(min(scores6))))
        if it%4==0:print(key,it,len(cols),m,maximum,flush=True)
        if maximum < -1e-9:
            co=catalog(clip(b),"E");co.update(hparams());w6=[];w8=[];wm=[];V6=np.full(1031,F(0),dtype=object);V8=np.full(410,F(0),dtype=object)
            for x,i in zip(u,active6):
                w=F(round(x/n6[i]*10**16),10**16);tag=l6[i]
                if not w:continue
                ar=np.array([F(int(z0),10**14) for z0 in bank[tag]],dtype=object) if tag in bank else cert_column(tag,b,co);V6+=w*ar;w6.append([tag,w])
            for x,i in zip(v,active8):
                w=F(round(x/n8[i]*10**16),10**16);tag=l8[i]
                if w:w8.append([tag,w]);V8+=w*rg[tag]
            with np.load(HERE/"colored8.npz") as packet:six=packet["six"]
            total=V6[six].sum(axis=1)/F(28)+V8[group]
            for x,i in zip(z,activeM):
                tag=tags[i];w=F(round(x/exnorm[tag]*10**16),10**16)
                if not w:continue
                sign,gamma,anc=exsrc[tag];arr=w*sign*((mats[tag[0]]@anc).astype(object)-gamma*(B@anc).astype(object))/F(28)
                total+=arr;wm.append([tag,w,anc.tolist()])
            exact=max(total);trace[-1]["replayed"]=str(exact)
            if exact<0:
                save("closure_"+key+".json",dict(upper=exact,box=b,key=key,weights6=w6,weights8=w8,marked=wm));break
        freshc=[int(i) for i in np.argsort(upper)[::-1] if i not in cols and upper[i]>sol.fun+1e-8][:48]
        freshr=[int(i) for i in np.argsort(scores6) if i not in set(active6) and scores6[i]<sol.fun-1e-7][:24]
        if not freshc and not freshr:break
        cols.update(freshc);active6+=freshr
    save("master_"+key+".json",dict(box=b,rows6=len(l6),rows8=len(l8),new_rows=len(tags),colored_types=len(group),seconds=time.monotonic()-st,trace=trace))
    print("finished",key,trace[-1],flush=True)
if __name__=="__main__":
    for key in sys.argv[1].split(","):solve(key,int(sys.argv[2]))

