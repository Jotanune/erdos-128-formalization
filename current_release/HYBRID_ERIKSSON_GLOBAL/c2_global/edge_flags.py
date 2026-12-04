from common2 import *
def build():
    A2=graphs()[2][1][1];flags,_=erik.gen_tf_flags(4,2,A2);fmap={z:i for i,z in enumerate(flags)};n=len(flags);assert n==10
    lut=np.full(32,-1,dtype=np.int16)
    for code in range(32):
        p,q=code&3,code>>2&3;e=code>>4
        adj=[[0,1,p&1,q&1],[1,0,p>>1,q>>1],[p&1,p>>1,0,e],[q&1,q>>1,e,0]]
        if not erik.has_triangle(4,adj):lut[code]=fmap[erik.canon_flag(4,2,adj)]
    # ABI: 1, pair edge, ordered AB+BA edge, RR edge, RR, AA+BB, AB+BA.
    out=np.zeros((410,n*n,7),dtype=np.int32)
    for h,adj in enumerate(graphs()[8][1]):
        A=np.array(adj,dtype=np.int16);p=P8[:,A[P8[0],P8[1]]!=0]
        if not p.shape[1]:continue
        pats={v:A[p[0],p[v]]+2*A[p[1],p[v]] for v in range(2,8)}
        def flag(i,j):return lut[pats[i]+4*pats[j]+16*A[p[i],p[j]]]
        ids=n*flag(4,5)+flag(6,7);assert min(ids)>=0
        e=A[p[2],p[3]];l,r=pats[2],pats[3];cross=((l==1)&(r==2))|((l==2)&(r==1));rr=(l==0)&(r==0);same=(l==r)&(l!=0)
        for k,w in enumerate((np.ones_like(e),e,e*cross,e*rr,rr,same,cross)):out[h,:,k]=np.bincount(ids,weights=w,minlength=n*n)
    np.savez_compressed(HERE/"edge_flags.npz",K=out)
    # Eriksson raw edgebase = 2(P-c) (both AB orderings removed).
    old=loadp("physical.pkl.gz")["edgebase"]
    assert np.array_equal(old[:,:,0],out[:,:,1]-out[:,:,2])
    assert np.array_equal(old[:,:,1],8*out[:,:,0])
    return out
def rules():
    base=[-4*T,F(1,2),F(-1,2),0,0,0,0]
    rows={k:base[:3]+[-m/2,n,0,0] for k,(m,n) in coeffs().items()}
    # Bipartite price of R via its optimal bipartition, randomized orientation.
    rows["cut_R"]=[-2*F(411,10000),F(1,2),F(-1,2),F(-1,2),F(4,47),0,0]
    # B09 couples i with P=rho/2 instead of only using the flat B03 floor.
    rows["cut_R_B09"]=[-2*F(2,47)-F(3,10)*F(151,1000),F(13,20),F(-1,2),F(-1,2),F(4,47),0,0]
    rows["variance_edge"]=base[:5]+[-4*T,4*T]  # r<=1 (different draw for squared degree difference)
    return rows
def inspect_raw():
    raw=np.load(HERE/"edge_flags.npz")["K"] if (HERE/"edge_flags.npz").exists() else build()
    ans={}
    for name,p in primals():
        pts={}
        for key,co in rules().items():
            M=(np.array(p)@(raw@np.array(co,dtype=float)) / 40320).reshape(10,10)
            lm,V=np.linalg.eigh((M+M.T)/2)
            v=np.rint(V[:,0]*100000).astype(np.int64)
            # Exact sign in the archived decimal entries, with an explicit rational square.
            den=math.lcm(*(F(z).denominator for z in co));sc=np.array([int(F(z)*den) for z in co],dtype=int)
            q=(raw@sc).astype(object)@(v.astype(object)[:,None]*v[None,:]).ravel()
            ww=[F(str(x)) for x in p];val=sum(z*v for z,v in zip(ww,q))/(40320*den*10**10)
            pts[key]=dict(min_eig=float(lm[0]),constant=float(M.sum()),rational=str(val),direction=v.tolist())
        ans[name]=pts;print(name,[(k,round(v["min_eig"],10)) for k,v in pts.items()],flush=True)
    localout("pilot.json",ans)
if __name__=="__main__":inspect_raw()

