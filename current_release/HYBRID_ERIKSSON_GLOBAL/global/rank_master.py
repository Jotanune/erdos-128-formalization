from global_sdp import *
from export_sos import evaluate
from collections import defaultdict
from scipy.optimize import linprog
import warnings
warnings.filterwarnings("ignore",message="Unrecognized options detected")
def master(cfg,b,rounds):
    start=time.monotonic();S,cat,raw,nams,other=build(cfg,b);base=len(S);cert=rd("coeff_input_original.json");C=[]
    desc=[dict(kind="L",family=k,index=i,coeff=c,den=den) for k,i,_,c,den in cat];mats=[];weights=[]
    phys=("edgebase","nebase","edgesh","nesh","v9");roots=("k2_sos_V_int","ne_v4_sos_V_int","she_sos_V_int","ne_v6_sos_V_int","v9_2k2_sos_V_int")
    flat={sb["label"].replace("t","gram_",1) if sb["label"]!="t0" else "gram_0_0":sb["V_int"] for sb in cert["sos_blocks"]}
    flat.update({k:cert[src] for k,src in zip(phys,roots)})
    mat_by_key={}
    for ix,((n,mat,ord0),(key,_,co,den)) in enumerate(zip(raw,nams)):
        l,r=np.triu_indices(n);perm=np.lexsort((l,r));l,r=l[perm],r[perm]
        mats.append((mat,l,r,ord0));mat_by_key.setdefault(key,[]).append(ix)
    def sq(ix,V):
        m,l,r,ord0=mats[ix];key,_,co,den=nams[ix]
        vec=np.array(V,dtype=float);v=vec[l]*vec[r]*np.where(l==r,1,2)
        q=np.asarray(m@v).ravel()
        if max(abs(q))==0:return
        C.append(q);desc.append(dict(kind="S",family=key,V=[list(map(int,V))],coeff=co,den=den))
    for k,W in flat.items():
        for v in W:sq(mat_by_key[k][0],v)
    for it in cert["e2_sos_terms"]:
        co=ucoeff(b,F(*it["delta"]),F(*it["kap"]),F(*it["lam"]),"mantel")
        ids=[j for j in mat_by_key["e2sos"] if nams[j][2]==list(map(str,co))]
        if ids:
            for v in it["V_int"]:sq(ids[0],v)
    if os.environ.get("HYBRID_WARM")=="yes":
        seen=set()
        for f in sorted(D.glob("master_*_rules.json")):
            for z in rd(f.name):
                key=z["family"]
                if z["kind"]!="S" or key not in mat_by_key:continue
                pick=[i for i in mat_by_key[key] if nams[i][2]==z["coeff"]]
                if not pick:continue
                for v in z["V"]:
                    ident=(pick[0],tuple(v))
                    if ident not in seen:
                        seen.add(ident);sq(pick[0],v)
    # Exact extra rows from a previous projected proof can be added independently.
    work=np.vstack([S,*C]);C.clear();history=[];name=f"master_{cfg}_{b.numerator}_{b.denominator}"
    savep(name+"_catalog.pkl.gz",(cat,nams,other))
    for itt in range(rounds):
        nrows=len(work);scale=np.maximum(np.max(abs(work),axis=1),1e-25);arr=sparse.csr_matrix(work/scale[:,None])
        sol=linprog(np.r_[np.zeros(410),-1.],A_ub=sparse.hstack((-arr,np.ones((nrows,1)))),b_ub=np.zeros(nrows),A_eq=np.r_[np.ones(410),0.][None,:],b_eq=[1.],bounds=[(0,None)]*410+[(None,None)],method="highs",options={"threads":1,"time_limit":55.,"dual_feasibility_tolerance":2e-8,"primal_feasibility_tolerance":2e-8})
        if not sol.success:print(name,"LP status",sol.message,flush=True);break
        d=sol.x[:-1];mu=-sol.ineqlin.marginals/scale;s=sol.x[-1]
        print(name,itt,nrows,s,flush=True);new_count=0;worst=0.
        for ix,(m,l,r,ord0) in enumerate(mats):
            k=int(r.max()+1);G=np.zeros((k,k));G[l,r]=d@m;G[r,l]=G[l,r]
            lam,V=np.linalg.eigh(G);norm=max(np.max(abs(m.data)),1e-15)
            worst=min(worst,float(lam[0])/norm)
            for lam0,v in zip(lam[:8],V.T[:8]):
                if lam0> -1e-8*norm:break
                sq(ix,np.rint(v*100000).astype(np.int64));new_count+=1
        history.append(dict(iteration=itt,nrows=nrows,s=s,min_psd_scaled=worst,new_squares=new_count))
        if s< -2e-8 or itt+1==rounds or not C:
            rules=[]
            for w,z,n in zip(mu,desc,scale):
                if w>0:
                    # Small weights can multiply archived basis vectors up to 10^11.
                    rounded=F(str(w)).limit_denominator(10**36)
                    if rounded:rules.append(dict(z,weight=str(rounded)))
            write(name+"_rules.json",rules);col=evaluate(rules,name);ceiling=max(col)
            np.savez_compressed(D/(name+"_d.npz"),primal=d)
            rec=dict(config=cfg,beta=str(b),rounds=history,ceiling=str(ceiling),display=float(ceiling),negative=sum(q<0 for q in col),seconds=time.monotonic()-start,columns=list(map(str,col)))
            write(name+"_receipt.json",rec);print("exact ceiling",name,float(ceiling),flush=True);break
        work=np.vstack([work,*C]);C.clear()
    return history
if __name__=="__main__":master(sys.argv[1],F(sys.argv[2]),int(sys.argv[3]))


