from common import *
from collections import defaultdict
def archival():
    out={}
    for tag in ("original","target","cap_target"):
        z=loadp("components_"+tag+".pkl.gz");v=[sum(c) for c in zip(*z.values())]
        w=weights();n=sum(w)
        out[tag]=dict(maximum=str(max(v)),numerical=float(max(v)),minimum=str(min(v)),at_dstar=str(sum(u*k/n for u,k in zip(w,v))),columns=list(map(str,v)))
    write("archival_columns.json",out)
def build_raw():
    data=loadp("physical.pkl.gz");grams=loadp("gram.pkl.gz")
    for (t,j),mat in grams.items():data[f"gram_{t}_{j}"]=mat
    return data
def evaluate(rules,cfg):
    extra=loadp(cfg+"_catalog.pkl.gz")[2];raw=build_raw()
    dens=[sum(map(sum,a)) for a in graphs()[8][1]]
    raw["lower_density"]=np.array([[[k,56]] for k in dens])
    total=np.zeros(410,dtype=object);group={}
    for r in rules:
        key=r["family"];co=list(map(F,r["coeff"]));den=r["den"]
        if key in extra:
            assert r["kind"]=="L" and co==[1] and r["index"]==0 and extra[key][1]==den
            raw[key]=extra[key][0].reshape(410,1,1)
        if key not in group:
            shape=raw[key].shape;group[key]=np.zeros((shape[1],len(co)),dtype=object)
        if r["kind"]=="L":
            mu=F(r["weight"]);assert mu>=0
            group[key][r["index"],:]+=[mu*c/den for c in co]
        else:
            V=np.array(r["V"],dtype=object);mu=F(r["weight"]);assert mu>=0
            q=(V.T@V).ravel()
            group[key]+=q[:,None]*np.array([mu*c/den for c in co],dtype=object)[None,:]
    for key,A in group.items():
        den=math.lcm(*(F(z).denominator for z in A.ravel()));coef=np.array([int(z*den) for z in A.ravel()],dtype=object)
        ar=raw[key]
        if sparse.issparse(ar):
            m=ar.tocoo();v=np.zeros(410,dtype=object);np.add.at(v,m.row,m.data.astype(object)*coef[m.col])
        else:v=ar.reshape(410,-1).astype(object)@coef
        total+=[F(z,den) for z in v]
    return list(total)
def extract(cfg,places=10):
    cfg=cfg+"_489_20000"
    nz=np.load(D/(cfg+".npz"));cats,names,extra=loadp(cfg+"_catalog.pkl.gz")
    z=nz["dual"];scales=nz["scalars"];off=411;sc=10**places; rules=[]
    for j,(key,idx,_,co,den) in enumerate(cats):
        v=max(0,round(float(z[off+j]/scales[j])*sc))
        if v:rules.append(dict(kind="L",family=key,index=idx,coeff=co,den=den,weight=str(F(v,sc))))
    off+=len(cats)
    for k,(key,_,co,den) in enumerate(names):
        if key.startswith("gram_"):
            _,t,i=key.split("_");t=int(t);i=int(i)
            n=math.isqrt(_gs[t,i].shape[1])
        elif key=="e2sos" or key=="nesh":n=4
        elif key=="v9":n=9
        elif key=="nebase":n=15
        elif key=="edgesh":n=3
        else:n=math.isqrt(_phy[key].shape[1])
        l,r=np.triu_indices(n);perm=np.lexsort((l,r));l,r=l[perm],r[perm]
        V=np.zeros((n,n));V[l,r]=z[off:off+len(l)]/np.where(l==r,1,np.sqrt(2.))/nz["grams"][k];V[r,l]=V[l,r];off+=len(l)
        lam,U=np.linalg.eigh(V);basis=np.rint((U*np.sqrt(np.maximum(lam,0))).T * (10**7)).astype(np.int64)
        basis=basis[np.any(basis,axis=1)]
        if len(basis):rules.append(dict(kind="S",family=key,V=basis.tolist(),coeff=co,den=den,weight=str(F(1,10**14))))
    assert off==len(z)
    write(cfg+"_SOS.json",rules);v=evaluate(rules,cfg)
    out=dict(ceiling=str(max(v)),display=float(max(v)),minimum=str(min(v)),positive=sum(p>0 for p in v),types=410,columns=list(map(str,v)),rules=len(rules))
    write(cfg+"_exact_columns.json",out);print(cfg,out["display"],out["positive"],flush=True)
if __name__=="__main__":
    archival()
    if len(sys.argv)>1:
        _gs=loadp("gram.pkl.gz");_phy=loadp("physical.pkl.gz")
        for cfg in sys.argv[1:]:extract(cfg)
