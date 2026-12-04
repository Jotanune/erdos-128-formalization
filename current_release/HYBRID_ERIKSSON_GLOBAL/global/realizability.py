from common import *
from scipy.optimize import milp,Bounds,LinearConstraint
def code(A,perm):
    return sum((A[perm[:,i],perm[:,j]].astype(np.int32)<<k for k,(i,j) in enumerate(itertools.combinations(range(7),2))))
def hist7():
    p=np.array(list(itertools.permutations(range(7))),dtype=np.int16);g7=graphs()[7][1]
    lut={}
    for h,adj in enumerate(g7):
        A=np.array(adj,dtype=np.int16);codes=code(A,p);ordered=np.argsort(codes);keys,counts=np.unique(codes[ordered],return_counts=True)
        for key,br in zip(keys,np.split(ordered,np.cumsum(counts)[:-1])):lut[int(key)]=(h,br)
    out={}
    for h,A0 in enumerate(graphs()[8][1]):
        A=np.array(A0,dtype=np.int16)
        for z in range(8):
            idx=np.array([v for v in range(8) if v!=z]);B=A[np.ix_(idx,idx)];cd=sum(int(B[i,j])<<k for k,(i,j) in enumerate(itertools.combinations(range(7),2)))
            hi,maps=lut[cd]
            # B[i,j]=canonical[p[i],p[j]]; assign extension to canonical[p[i]].
            bits=np.sum((A[z,idx][None,:].astype(np.int32)<<p[maps,:]),axis=1)
            tab=out.setdefault(hi,np.zeros((410,128),dtype=np.int32));np.add.at(tab[h],bits,1)
    savep("ext7.pkl.gz",out)
def scan7(w,cap=F(919,2500)):
    data=loadp("ext7.pkl.gz");rows=[];gm=graphs()[7][1]
    for h,tab in data.items():
        nonzero=np.flatnonzero(tab.sum(axis=0));probs=w@tab
        if sum(probs)<1e-14:continue
        probs=probs/probs.sum();valid=[k for k in nonzero if k];m=len(valid)
        pair=[(i,j) for i in range(m) for j in range(i) if not(valid[i]&valid[j])]
        if not pair:choice=valid
        else:
            aa=sparse.coo_matrix((np.ones(2*len(pair)),(np.repeat(np.arange(len(pair)),2),np.ravel(pair))),shape=(len(pair),m)).tocsr()
            zz=milp(-probs[valid],integrality=np.ones(m),bounds=Bounds(0,1),constraints=LinearConstraint(aa,-np.inf,1),options={"time_limit":3.0,"mip_rel_gap":1e-6})
            if zz.x is None:continue
            choice=[valid[i] for i,v in enumerate(zz.x) if v>.5]
        assert all(i&j for i,j in itertools.combinations(choice,2))
        posterior=probs[choice].sum();rows.append(dict(h=int(h),masks=list(map(int,choice)),posterior=float(posterior),gap=float(cap)-float(posterior)))
    return sorted(rows,key=lambda x:x["gap"])
@lru_cache(None)
def extension_cache():
    return loadp("ext7.pkl.gz")
def vector7(row,cap=F(919,2500)):
    tab=extension_cache()[row["h"]];den=int(tab.sum(axis=1).max())
    # unit scale per row can be arbitrary positive; use genuinely unrooted event probability
    adj=graphs()[7][1][row["h"]];pp=np.array(list(itertools.permutations(range(7))),dtype=int)
    arr=code(np.array(adj,dtype=int),pp);aut=int(sum(arr==arr[0]))
    return cap.numerator*tab.sum(axis=1)-cap.denominator*tab[:,row["masks"]].sum(axis=1),cap.denominator*aut*8
if __name__=="__main__":
    if not (D/"ext7.pkl.gz").exists():hist7()
    w=np.array(weights(),dtype=float);rows=scan7(w)
    ww=weights()
    for r in rows:
        v,q=vector7(r);r["exact"]=str(sum(int(a)*y for a,y in zip(v,ww))/(q*sum(ww)))
    write("seven_independent.json",rows);print("negative",sum(F(x['exact'])<0 for x in rows),"best",rows[0],flush=True)


