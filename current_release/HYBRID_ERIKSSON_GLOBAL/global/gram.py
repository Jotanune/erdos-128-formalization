from common import *
def indices(t,ti,ta):
    m=(8-t)//2;ell=t+m
    root_edges=list(itertools.combinations(range(t),2))
    suffix=[(j,k) for k in range(t,ell) for j in range(t)]+list(itertools.combinations(range(t,ell),2))
    # Enumerate assignments to the free-to-root edges and free-free edges, canonicalizing only free labels.
    lut=np.full(1<<len(suffix),-1,dtype=np.int32);reps={}
    for mask in range(len(lut)):
        A=np.zeros((ell,ell),dtype=np.int16);A[:t,:t]=ta if t else np.zeros((0,0))
        for bit,(i,j) in enumerate(suffix):A[i,j]=A[j,i]=mask>>bit&1
        if np.any((A@A)*A):continue
        can=erik.canon_flag(ell,t,A.tolist())
        if can not in reps:reps[can]=len(reps)
        lut[mask]=reps[can]
    # The verifier uses increasing signature integer for t=6.
    order=sorted(reps) if t!=6 else None
    if t<6:
        ranks={key:i for i,key in enumerate(order)};mapping=np.array([ranks[k] for k in reps])
        lut[lut>=0]=mapping[lut[lut>=0]]
    else:lut[lut>=0]=np.arange(sum(lut>=0))
    return len(reps),lut,suffix
def build():
    typ={};all_g=graphs()
    for t in (0,2,4,6):
        for ti,ta in enumerate(all_g[t][1] if t else [[]]):
            n,lut,suffix=indices(t,ti,ta);target=sum(ta[i][j]<<k for k,(i,j) in enumerate(itertools.combinations(range(t),2)))
            typ[t,ti]=(target,n,lut,suffix,[],[],[])
    out={}
    for hid,A0 in enumerate(all_g[8][1]):
        A=np.array(A0,dtype=np.int32);edges={(u,v):A[P8[u],P8[v]] for u,v in itertools.combinations(range(8),2)}
        for t in (0,2,4,6):
            mp=sum((edges[i,j]<<k for k,(i,j) in enumerate(itertools.combinations(range(t),2))),np.zeros(P8.shape[1],dtype=np.int32))
            m=(8-t)//2
            sfx=typ[t,0][3]
            def code(shift):
                E=lambda i:i+shift if i>=t else i
                return sum(edges[E(i),E(j)]<<k for k,(i,j) in enumerate(sfx))
            c1=code(0);c2=code(m)
            for ti in range(len(all_g[t][1]) if t else 1):
                target,n,lut,suffix,indices0,counts,indptr=typ[t,ti]
                ix=np.flatnonzero(mp==target);f1=lut[c1[ix]];f2=lut[c2[ix]]
                assert np.all(f1>=0) and np.all(f2>=0)
                c,v=np.unique(f1*n+f2,return_counts=True);indices0.extend(c);counts.extend(v);indptr.append(len(counts))
        if hid%100==0:print("raw Gram",hid,flush=True)
    for (t,ti),(_,n,_,_,ids,v,end) in typ.items():
        out[t,ti]=sparse.csr_matrix((v,ids,np.r_[0,end]),shape=(410,n*n))
    savep("gram.pkl.gz",out)
    cert=json.loads((EXT/"certificates"/"erdos128_n8_31_1250.json").read_text());parts=loadp("components_original.pkl.gz")
    for t in (0,2,4,6):
        total=np.zeros(410,dtype=object)
        for j,sb in enumerate([sb for sb in cert["sos_blocks"] if sb["label"].startswith(f"t{t}_") or t==0 and sb["label"]=="t0"]):
            ti=int(sb["label"].split("_")[-1]) if t else 0
            W=np.array(sb["V_int"],dtype=object);Q=W.T@W;mt=out[t,ti].tocoo();np.add.at(total,mt.row,mt.data.astype(object)*Q.ravel()[mt.col])
        vals=[F(int(z),40320*cert["denom"]**2) for z in total]
        if vals!=parts[str(t)]:print("MISMATCH",t,cert["sos_blocks"][0]["label"],max(abs(float(x-y)) for x,y in zip(vals,parts[str(t)])))
        else:print("reproduced",t,flush=True)
if __name__=="__main__":build()

