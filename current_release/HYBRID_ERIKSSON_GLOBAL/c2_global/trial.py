from edge_flags import *
from localcuts import scan,table
import global_sdp as prior
from scipy.optimize import linprog
from collections import defaultdict
import warnings
warnings.filterwarnings("ignore",message="Unrecognized options detected")
TILT=F(1,68);RHO0=F(3197,10000)
def observations(lo,hi):
    AR=table();GG=loadp("gram.pkl.gz");old=locread("cutpilot.json");seeds=set()
    for vals in old.values():
        seeds.update((z["h"],z["sign"]) for z in vals if z["sl"]<1e-8)
    for h,E in enumerate(AR):
        n=math.isqrt(E.shape[1]);M=GG[6,h].tocsr();tot=np.asarray(M.sum(axis=1)).ravel();ed=E.sum(axis=1);qm=masks(graphs()[6][1][h])
        Z=np.array([[(p>>j)&1 for j in range(6)] for p in qm]);ones=np.ones(n,dtype=int);grads=M@np.repeat(Z,n,axis=0)
        aa=graphs()[6][1][h];t=TILT
        floor=F(2,47)-F(3,20)*(hi/2-F(151,1000));assert floor*(1-t)**2>F(1,25)
        for tag,z in (("DL",lo),("DU",hi)):
            co=(1 if tag=="DL" else -1);yield (f"{tag}_{h}",co*(z.denominator*ed-z.numerator*tot),40320*z.denominator)
        # Uniform perturbation at individual vertices and at every rooted edge, including asymmetric endpoint weights.
        for j,k in itertools.combinations_with_replacement(range(6),2):
            if k!=j and not aa[j][k]:continue
            for lam in ([F(1)] if k==j else [F(1,4),F(1,2),F(3,4)]):
                c=[RHO0-t*t*2*lam*(1-lam)*aa[j][k],-(1-t)**2,-2*t*(1-t)*lam,-2*t*(1-t)*(1-lam)]
                den=math.lcm(*(F(z).denominator for z in c));v=sum(int(z*den)*a for z,a in zip(c,[tot,ed,grads[:,j],grads[:,k]]))
                yield (f"TIP_{h}_{j}_{k}_{lam}",v,40320*den)
        for _,sign in sorted(k for k in seeds if k[0]==h):yield cutrow(h,sign,E,tot,ed)
def cutrow(h,sign,E,tot,ed):
    z=np.array(list(sign));s=(z[:,None]==z[None,:]).ravel();mono=E@s
    c=[F(1,2),F(3,40),-F(2,47)-F(3,20)*F(151,1000)];d=math.lcm(*(x.denominator for x in c))
    return f"cut_{h}_{sign}",sum(int(q*d)*a for q,a in zip(c,[mono,ed,tot])),40320*d

def trial(tag,lo,hi,its):
    start=time.monotonic();S,cat,raw,nams,other=prior.build("EG",T)
    rows=list(S);types=[("raw",i) for i in range(len(rows))];cat=list(cat)
    extra={};md=[];bigrules={};AA=np.load(HERE/"edge_flags.npz")["K"];cur=[];mats=[]
    def add(key,v,d):
        if key in extra:return
        extra[key]=(v,d);rows.append(np.asarray(v,dtype=float)/d);types.append(("new",key))
    for k,v,d in observations(lo,hi):add(k,v,d)
    from local_extra import extra_rows
    for k,v,d in extra_rows(lo,hi):add(k,v,d)
    def sq(ind,V):
        n,K,ordinary=mats[ind];V=np.array(V,dtype=np.int64);l,r=np.triu_indices(n);perm=np.lexsort((l,r));l,r=l[perm],r[perm]
        rho=np.asarray(K@(V[l].astype(float)*V[r]*np.where(l==r,1,2))).ravel()
        if max(abs(rho))<1e-100:return
        rows.append(rho);types.append(("square",ind,V.tolist()))
    for a in raw:mats.append(a)
    for key,co in rules().items():
        mat=AA@np.array(co,dtype=float);l,r=np.triu_indices(10);s=np.lexsort((l,r));l,r=l[s],r[s]
        K=sparse.csr_matrix((mat[:,10*l+r]+mat[:,10*r+l])/(2*40320));mats.append((10,K,False));bigrules[len(mats)-1]=(key,co)
    keys=defaultdict(list)
    for i,(k,_,co,den) in enumerate(nams):keys[k].append(i)
    cert=rd("coeff_input_original.json");seeds=set()
    for sb in cert["sos_blocks"]:
        k=sb["label"].replace("t","gram_",1) if sb["label"]!="t0" else "gram_0_0"
        for v in sb["V_int"]:seeds.add((keys[k][0],tuple(v)))
    for f in OLD.glob("master_*_rules.json"):
        for z in json.loads(f.read_bytes()):
            if z["kind"]!="S":continue
            matches=[i for i in keys[z["family"]] if nams[i][2]==z["coeff"]]
            if matches:
                for v in z["V"]:seeds.add((matches[0],tuple(v)))
    use_half=tag not in ("upper","full")
    if use_half:
        from halfcut import cut_vectors
        hh=locread("halfbank.json")
        for key,v,d in cut_vectors(hh,hi):add(key,v,d)
        for previous in ("upper","full","fullH"):
            path=HERE/(previous+"_dual.json")
            if not path.exists():continue
            for z in json.loads(path.read_bytes()):
                key=z["family"]
                if z["kind"]=="S":
                    sel=[m for m in keys[key] if nams[m][2]==z["coeff"]]
                    if sel:
                        for v in z["V"]:seeds.add((sel[0],tuple(v)))
                elif "," in key:
                    i=next((ix for ix,(name,co) in bigrules.items() if key.startswith(name+"_")),None)
                    if i is not None:
                        suffix=key.rsplit("_",1)[1]
                        try:vv=tuple(map(int,suffix.split(",")))
                        except ValueError:continue
                        if len(vv)==10:seeds.add((i,vv))
    for n,pts in locread("pilot.json").items():
        for i,(key,co) in bigrules.items():seeds.add((i,tuple(pts[key]["direction"])))
    for i,v in sorted(seeds):sq(i,v)
    AR=table();G=loadp("gram.pkl.gz");history=[]
    for it in range(its):
        work=np.stack(rows);norm=np.maximum(np.max(abs(work),axis=1),1e-100);R=sparse.csr_matrix(work/norm[:,None]);n=len(rows)
        sol=linprog(np.r_[np.zeros(410),-1.],A_ub=sparse.hstack((-R,np.ones((n,1)))),b_ub=np.zeros(n),A_eq=np.r_[np.ones(410),0.][None,:],b_eq=[1.],bounds=[(0,None)]*410+[(None,None)],method="highs",options={"threads":1,"time_limit":65.,"primal_feasibility_tolerance":2e-8,"dual_feasibility_tolerance":2e-8})
        if not sol.success:print(tag,"failed",sol.message,flush=True);break
        p=sol.x[:-1];mu=-sol.ineqlin.marginals/norm;upp=float(np.max(mu@work));history.append(dict(it=it,nrows=n,numerical_ceiling=upp,s=sol.x[-1]))
        print(tag,it,n,sol.x[-1],upp,flush=True)
        if upp< -1e-8 or it==its-1:
            rr=[];chosen={}
            for val,dsc in zip(mu,types):
                if val<=0:continue
                kind=dsc[0]
                if kind=="raw":
                    key,j,_,coef,den=cat[dsc[1]];r0=dict(kind="L",family=key,index=j,coeff=coef,den=den)
                elif kind=="square" and dsc[1]<len(raw):
                    key,_,coef,den=nams[dsc[1]];r0=dict(kind="S",family=key,V=[dsc[2]],coeff=coef,den=den)
                elif kind=="new":
                    key=dsc[1];chosen[key]=extra[key];r0=dict(kind="L",family=key,index=0,coeff=["1"],den=extra[key][1])
                else:
                    key,coef=bigrules[dsc[1]];v=np.array(dsc[2],dtype=object)
                    den=math.lcm(*(F(q).denominator for q in coef));cc=np.array([int(F(q)*den) for q in coef],dtype=np.int64)
                    vv=(AA@cc).astype(object)@(v[:,None]*v[None,:]).ravel();key+="_"+",".join(map(str,v));chosen[key]=(vv,40320*den)
                    r0=dict(kind="L",family=key,index=0,coeff=["1"],den=40320*den)
                rr.append(dict(r0,weight=str(F(str(val)))))
            localout(tag+"_dual.json",rr);localout(tag+".json",dict(density=[str(lo),str(hi)],rounds=history,seconds=time.monotonic()-start,active=len(rr),new_active=list(chosen)))
            with gzip.open(HERE/(tag+"_catalog.pkl.gz"),"wb") as file:pickle.dump((cat,nams,{**other,**chosen}),file)
            np.savez_compressed(HERE/(tag+"_primal.npz"),primal=p);break
        for z in scan(p,100+it,24):
            if z["sl"]>=-1e-10:continue
            h=z["h"];E=AR[h];total=np.asarray(G[6,h].sum(axis=1)).ravel();add(*cutrow(h,z["sign"],E,total,E.sum(axis=1)))
        if use_half:
            from halfcut import inspect_cuts,cut_vectors
            hrows=inspect_cuts(p,hi,71+it,8)
            for key,v,d in cut_vectors([x for x in hrows if x[0]<-1e-10][:130],hi,AR):add(key,v,d)
        for ind,(n,K,ord0) in enumerate(mats):
            l,r=np.triu_indices(n);s=np.lexsort((l,r));l,r=l[s],r[s];M=np.zeros((n,n));M[l,r]=p@K;M[r,l]=M[l,r]
            lam,V=np.linalg.eigh(M);scale=max(max(abs(K.data)),1e-12)
            for x,v in zip(lam[:8],V.T[:8]):
                if x>=-1e-9*scale:break
                sq(ind,np.rint(v*100000).astype(np.int64))
if __name__=="__main__":trial(sys.argv[1],F(sys.argv[2]),F(sys.argv[3]),int(sys.argv[4]))


