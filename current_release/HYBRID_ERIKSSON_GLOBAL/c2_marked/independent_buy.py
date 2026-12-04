"""Both physical halves of a signature independent set; rooted squares of its outside price."""
import os
for opt in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","MKL_NUM_THREADS"):os.environ[opt]="3"
from c4_portfolio import cm,ROOT,read,put,F
from functools import lru_cache
from itertools import combinations
from scipy import sparse
import numpy as np,sys,math
@lru_cache(None)
def kernel(h):
    g=cm.probe.graphs()[4][1][h];masks=cm.probe.masks(g)
    adj={i:{j for j in range(1,len(masks)) if i!=j and masks[i]&masks[j]} for i in range(1,len(masks))}
    def bk(r,p,x):
        if not (p or x):
            yield tuple(sorted(r));return
        pivot=max(p|x,key=lambda i:len(p&adj[i]))
        for j in sorted(p-adj[pivot]):
            yield from bk(r|{j},p&adj[j],x&adj[j]);p=p-{j};x=x|{j}
    hist=sparse.load_npz(cm.H/"global"/f"hist_4_{h}.npz")
    return masks,tuple(bk(set(),set(adj),set())),hist
def ingredients(h,ind):
    masks,fams,hist=kernel(h);n=len(masks);assert ind and len(ind)==len(set(ind)) and all(0<i<n for i in ind)
    assert all(masks[i]&masks[j] for i,j in combinations(ind,2))
    t=np.zeros(n,dtype=np.int64);t[list(ind)]=1
    return hist,n,t
def row(mode,h,ind,b,vector):
    assert 0<b<1
    H,n,S=ingredients(h,ind);u=1-S
    if mode=="A":
        v=np.asarray(vector,dtype=np.int64);assert len(v)==n and max(abs(v))<=100000
        # Square roots and b denominators may magnify host totals beyond machine integers.
        den=2*b.denominator
        e=np.array([-8*b.numerator,b.denominator-8*b.numerator],dtype=np.int64)
        raw=np.einsum("e,i,j,k,l->eijkl",e,u,u,v,v)
    elif mode=="B":
        assert not vector
        # 8 * B before clearing the denominator of b. C = E[edge 1_S(first)].
        risk=(1-2*S);ar=np.ones(n,dtype=np.int64);e=np.array([0,1]);one=np.ones(2,dtype=np.int64)
        raw=(np.einsum("e,i,j,k,l->eijkl",e,ar,ar,risk,risk)+
             2*np.einsum("e,i,j,k,l->eijkl",e,S,ar,risk,ar))*b.denominator-8*b.numerator*np.einsum("e,i,j,k,l->eijkl",one,ar,ar,u,u)
        den=8*b.denominator
    else:raise ValueError(mode)
    # Propagate integers exactly by row, including when denominators are large.
    z=H.tocoo();q=np.zeros(410,dtype=object);np.add.at(q,z.row,z.data.astype(object)*raw.ravel()[z.col].astype(object))
    return "IB4_"+mode+"_"+str(h)+"_"+".".join(map(str,ind))+"_"+".".join(map(str,vector)),q,40320*den
def pricing(p,b):
    choices=[]
    for h in range(7):
        masks,fs,H=kernel(h);n=len(masks);arr=np.asarray(p@H).reshape(2,n,n,n,n)/40320
        if arr.sum()<1e-12:continue
        for ids in fs:
            _,_,S=ingredients(h,ids);u=1-S
            M=np.einsum("eijkl,i,j,e->kl",arr,u,u,np.array([-4*float(b),.5-4*float(b)]),optimize=True)
            L,V=np.linalg.eigh((M+M.T)/2)
            for lam,w in zip(L,V.T):
                if lam>=-1e-12:break
                z=np.rint(w*100000).astype(np.int64)
                if z[np.flatnonzero(z)[0]]<0:z=-z
                choices.append((float(lam),"A",h,ids,z.tolist()))
            s=1-2*S
            val=(np.einsum("ijkl,k,l->",arr[1],s,s)/8+
                np.einsum("ijkl,i,k->",arr[1],S,s)/4-float(b)*np.einsum("eijkl,k,l->",arr,u,u))
            if val< -1e-12:choices.append((float(val),"B",h,ids,[]))
    return sorted(choices,key=lambda ent:ent[0])
def scan(name):
    vv=np.load(ROOT/(name+"_primal.npz"))["primal"];p=[max(F(0),F.from_float(float(v))) for v in vv]
    d=math.lcm(*(v.denominator for v in p));pw=np.array([int(v*d) for v in p],dtype=object);den=sum(pw);b=F(3,125)
    q=pricing(np.array([float(w/den) for w in pw]),b);out=[]
    for approx,mode,h,ids,z in q[:48]:
        key,v,n=row(mode,h,ids,b,z);val=F(int(pw@v),int(den)*n*(10**10 if mode=="A" else 1))
        assert abs(float(val)-approx)<1e-10
        if val<0:out.append(dict(family=key,margin=val))
    put(ROOT/(name+"_independent_buy.json"),dict(primal=name,b=b,host_types=7,total_families=sum(len(kernel(h)[1]) for h in range(7)),separated=len(q),rows=out))
    print(name,len(q),[(r["family"][:14],float(r["margin"])) for r in out[:3]],flush=True)
if __name__=="__main__":
    for tag in sys.argv[1:]:scan(tag)
