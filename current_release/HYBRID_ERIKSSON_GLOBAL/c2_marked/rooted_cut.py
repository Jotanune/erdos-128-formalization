"""A signed cut and the square of a rooted extension, using four free vertices."""
import os
for opt in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","MKL_NUM_THREADS"):os.environ[opt]="3"
from independent_buy import kernel,ROOT,read,put,F
from functools import lru_cache
import numpy as np,sys,math
def weights(mode,b,h,I):
    if mode=="MC":return F(1,4),-I,F(1,4),F(0)
    ell=F(mode);assert ell>0 and h/2>=4*b
    r=h/2-4*b
    return F(1,4),r*ell/2-2*b,F(1,4),r/(2*ell)-2*b
def row(key,b,h,I):
    _,typ,mode,sg,v=key.split("_");typ=int(typ);v=np.array([int(x) for x in v.split(".")],dtype=np.int64)
    g=np.array([1 if s=="+" else -1 for s in sg],dtype=np.int64);q=len(g)
    mats,_,H=kernel(typ);assert len(mats)==q==len(v) and set(sg)<=set("+-") and max(abs(v))<=100000
    cs=weights(mode,b,h,I);D=math.lcm(*(x.denominator for x in cs));aa,bb,cc,dd=[int(x*D) for x in cs]
    # Do not multiply a large rational denominator into squared coordinates in fixed-width integers.
    a=bb+dd*(g[:,None]*g[None,:]);e=aa+cc*(g[:,None]*g[None,:]);v2=v[:,None]*v[None,:]
    ar=np.stack((a,a+e)).astype(object)[:,:,:,None,None]*v2[None,None,None,:,:].astype(object)
    Q=H.tocoo();z=np.zeros(410,dtype=object);np.add.at(z,Q.row,Q.data.astype(object)*ar.ravel()[Q.col])
    return key,z,D*40320
@lru_cache(None)
def search_masks(n):
    v=np.arange(1<<(n-1),dtype=np.int32)[:,None]
    return np.hstack((np.ones((len(v),1)),1-2*((v>>np.arange(n-1))&1))).astype(float)
def proposals(p,b,h,I,nmax=18):
    ans={};rng=np.random.default_rng(128)
    for t in (0,1,2,3,4,5,6):
        ms,_,T=kernel(t);n=len(ms);H=np.asarray(p@T).reshape(2,n,n,n,n)/40320;K=H[0]+H[1];E=H[1]
        if K.sum()<1e-10:continue
        signs=search_masks(n);bank=np.vstack([np.ones(n),rng.choice((-1,1),(3,n))])
        for mode in ("MC","1/28","1/14","1/8","1/4"):
            aa,bb,cc,dd=map(float,weights(mode,b,h,I))
            central=(aa*E+bb*K).sum(axis=(0,1));M4=cc*E+dd*K
            for init in bank:
                g=init.copy();previous=None
                for it in range(5):
                    M=central+np.einsum("i,j,ijkl->kl",g,g,M4,optimize=True)
                    lam,V=np.linalg.eigh((M+M.T)/2);x=V[:,0]
                    if lam[0]<-1e-11:
                        w=np.rint(x*100000).astype(np.int64)
                        if w[np.flatnonzero(w)[0]]<0:w=-w
                        policy="".join("+" if a>0 else "-" for a in g)
                        key="RC4_"+str(t)+"_"+mode+"_"+policy+"_"+".".join(map(str,w))
                        ans[key]=float(lam[0])
                    B=np.einsum("ijkl,k,l->ij",M4,x,x,optimize=True);scores=np.einsum("ij,ij->i",signs@B,signs)
                    pos=int(np.argmin(scores))
                    if previous==pos:break
                    g=signs[pos];previous=pos
    return sorted(ans,key=ans.get)[:nmax]
def scan(tag,b,l,h,I):
    f=ROOT/(tag+"_primal.npz")
    if f.exists():vals=np.load(f)["primal"]
    else:vals=read(ROOT/(tag+".json"))["primal"]
    p=[max(F(0),F.from_float(float(w))) for w in vals];Q=math.lcm(*(w.denominator for w in p));v=np.asarray([int(w*Q) for w in p],dtype=object);D=int(sum(v))
    out=[]
    for key in proposals(np.array([float(w/D) for w in v]),b,h,I):
        _,num,den=row(key,b,h,I);val=F(int(v@num),D*den*10**10)
        if val<0:out.append(dict(family=key,price=val))
    put(ROOT/(tag+"_cut_squares.json"),dict(b=b,density=[l,h],I=I,rows=out))
    print(tag,len(out),[(x["family"][:14],float(x["price"])) for x in out[:3]],flush=True)
if __name__=="__main__":scan(sys.argv[1],*(F(z) for z in sys.argv[2:]))
