from slabs import *
from common2 import graphs,erik
from itertools import permutations,combinations
def coords(adj,vs):
    return sum(int(adj[i][j])<<k for k,(i,j) in enumerate(combinations(vs,2)))
def small(n):
    gs=graphs();perm=list(permutations(range(n)));answer={}
    for t in range(0,n,2):
        for ti,A in enumerate(gs[t][1] if t else [[]]):
            tar=coords(A,range(t));ell=(n+t)//2;key,fl=erik.gen_tf_flags(ell,t,A);index={k:i for i,k in enumerate(key)}
            mat=np.zeros((len(gs[n][1]),len(key),len(key)),dtype=np.int32);cache={}
            def flag(x):
                if x not in cache:
                    X=erik.mask_to_adj(ell,x,list(combinations(range(ell),2)))
                    cache[x]=index[erik.canon_flag(ell,t,X)]
                return cache[x]
            for h,B in enumerate(gs[n][1]):
                for p in perm:
                    tau=p[:t]
                    if coords(B,tau)!=tar:continue
                    i=flag(coords(B,tau+p[t:ell]));j=flag(coords(B,tau+p[ell:]));mat[h,i,j]+=1
            assert np.array_equal(mat,mat.swapaxes(1,2))
            answer[n,t,ti]=mat
    return answer
def make():
    G=graphs();d={**small(4),**small(6)};A4=np.zeros((410,7,3),dtype=np.int16)
    lut={}
    for j,g in enumerate(G[4][1]):
        for p in permutations(range(4)):lut[coords(g,p)]=j
    for i,adj in enumerate(G[8][1]):
        for vs in combinations(range(8),4):
            k=lut[coords(adj,vs)];tail=[j for j in range(8) if j not in vs];a,b,c0,d0=tail
            e=sum(adj[p][q] for p,q in combinations(tail,2));both=adj[a][b]*adj[c0][d0]+adj[a][c0]*adj[b][d0]+adj[a][d0]*adj[b][c0]
            A4[i,k]+=(6,e,2*both)
    br=read(H/"audit"/"bridge_tables.json");A6=np.stack((br["counts"],br["edges"]),axis=2)
    assert np.all(A4[:,:,0].sum(axis=1)==420) and np.all(A6[:,:,0].sum(axis=1)==28)
    np.savez_compressed(ME/"rooted_density_grams.npz",A4=A4,A6=A6,**{"m"+"_".join(map(str,k)):v for k,v in d.items()})
    return d,A4,A6
@lru_cache(None)
def tables_lg():
    if not (ME/"rooted_density_grams.npz").exists():return make()
    with np.load(ME/"rooted_density_grams.npz") as f:return {tuple(map(int,k[1:].split("_"))):f[k] for k in f if k.startswith("m")},f["A4"],f["A6"]
def localizers(lo,hi):
    d,a4,a6=tables_lg()
    out=[]
    for (n,t,ti),M in d.items():
        modes=[("lower",(F(1),-lo)),("upper",(-F(1),hi))] if n==6 else [("interval",(-lo*hi,lo+hi,-F(1)))]
        for label,cs in modes:
            if n==6:

                # Cast before multiplication: projected counts can exceed int16 in thin rational subbands.
                pre=a6[:,:,1].astype(np.int64)*int(cs[0]*cs[1].denominator)+a6[:,:,0].astype(np.int64)*cs[1].numerator
                den=cs[1].denominator*28
            else:
                cd=math.lcm(*(z.denominator for z in cs));pre=a4.astype(np.int64)@np.array([int(z*cd) for z in cs],dtype=np.int64);den=420*cd
            nn=M.shape[1];arr=(pre@M.reshape(len(M),-1)).reshape(410,nn,nn)
            out.append(((n,t,ti,label),arr,den*math.factorial(n)))
    return out
def price_local(P,lo,hi,maxn=200):
    ans=[]
    for name,M,den in localizers(lo,hi):
        M0=np.tensordot(P,M.astype(float)/den,axes=(0,0));eig,vec=np.linalg.eigh(M0)
        for v,w in zip(eig,vec.T):
            if v>=-1e-13:break
            z=np.rint(w*100000).astype(np.int64);z=z if z[np.flatnonzero(z)[0]]>0 else -z
            ans.append((float(v),name,z.tolist()))
    return sorted(ans,key=lambda s:s[0])[:maxn]
def regress():
    d,a4,a6=tables_lg();p=np.load(C/"ratchet"/"c3w240c_primal.npz")["primal"];lo,hi=F(1243,5000),F(3197,10000);q=[F.from_float(float(z)) for z in p]
    q=[max(F(0),v) for v in q];norm=sum(q);q=np.array([v/norm for v in q],dtype=object)
    z=price_local(np.asarray(q,float),lo,hi);lb={tag:(M,den) for tag,M,den in localizers(lo,hi)};ans=[]
    for _,tag,v in z:
        ar,den=lb[tag];vec=np.array(v,dtype=object);vv=(vec[:,None]*vec[None,:]).ravel()
        num=ar.reshape(410,-1).astype(object)@vv;score=F(q@num)/F(den*10**10)
        if score<0:ans.append(dict(tag=tag,v=v,score=score))
    store("rooted_density_probe.json",dict(rooted_matrices=len(lb),target="3/125",domain=[lo,hi],negative=ans));print(len(lb),len(ans),ans[:1])
if __name__=="__main__":regress()

