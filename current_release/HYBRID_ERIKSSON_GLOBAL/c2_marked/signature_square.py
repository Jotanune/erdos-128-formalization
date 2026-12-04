"""Separate signature-mass localizers at order eight without materializing a dense four-index array."""
import os
for opt in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","MKL_NUM_THREADS"):os.environ[opt]="3"
from c4_portfolio import cm,cubic,ROOT,put,read,F
from functools import lru_cache
from itertools import permutations,combinations
import numpy as np,sys,math
CAP=F(371,1000);DEN=math.factorial(8)
@lru_cache(None)
def kernel(h):
    A=cm.arm.tables()[5,h];tri,mat=cubic.cubetables()[h]
    G=cm.probe.graphs()[5][1][h]
    masks=[v for v in range(32) if all(not(G[i][j] and v&(1<<i) and v&(1<<j)) for i,j in combinations(range(5),2))]
    assert len(masks)==A.shape[-1]
    return np.array(masks),tri,mat
@lru_cache(None)
def families(h):
    masks,_,_=kernel(h);adj={i:{j for j in range(1,len(masks)) if i!=j and masks[i]&masks[j]} for i in range(1,len(masks))}
    def bk(r,p,x):
        if not (p or x):
            yield tuple(sorted(r));return
        pivot=max(p|x,key=lambda i:len(p&adj[i]))
        for j in sorted(p-adj[pivot]):
            yield from bk(r|{j},p&adj[j],x&adj[j]);p=p-{j};x=x|{j}
    return tuple(bk(set(),set(adj),set()))
def row(h,inds,z):
    masks,tr,table=kernel(h);assert all(i>0 for i in inds) and all(masks[i]&masks[j] for i,j in combinations(inds,2))
    assert len(z)==len(masks) and len(inds)>0 and len(set(inds))==len(inds)
    v=np.array(z,dtype=object);f=np.full(len(v),CAP.numerator,dtype=object);f[list(inds)]-=CAP.denominator
    num=np.zeros(tr.shape[1],dtype=object)
    for a,b,c in permutations(range(3)):num+=f[tr[a]]*v[tr[b]]*v[tr[c]]
    name="ISQ_"+str(h)+"_"+".".join(map(str,inds))+"_"+".".join(map(str,z))
    return name,table.astype(object)@num,6*DEN*CAP.denominator
def prices(p,max_rows=50):
    out=[]
    for h in cubic.cubetables():
        masks,tr,tab=kernel(h);freq=p@tab/DEN
        if sum(freq)<1e-14:continue
        n=len(masks)
        for inds in families(h):
            f=np.full(n,float(CAP));f[list(inds)]-=1
            M=np.zeros((n,n))
            for a,b,c in permutations(range(3)):
                M+=np.bincount(n*tr[b]+tr[c],weights=f[tr[a]]*freq/6,minlength=n*n).reshape(n,n)
            e,V=np.linalg.eigh((M+M.T)/2)
            for lam,w in zip(e,V.T):
                if lam>=-1e-12:break
                z=np.rint(w*100000).astype(np.int64)
                if z[np.flatnonzero(z)[0]]<0:z=-z
                out.append((float(lam),int(h),inds,z.tolist()))
    return sorted(out,key=lambda a:a[0])[:max_rows]
def scan(file):
    raw=np.load(file)["primal"];p=[max(F(0),F.from_float(float(v))) for v in raw];d=math.lcm(*(x.denominator for x in p));pw=np.array([int(x*d) for x in p],dtype=object);total=int(sum(pw))
    archive=[];flo=np.array([float(w/total) for w in pw]);choices=prices(flo)
    for val,h,inds,z in choices:
        n,vec,den=row(h,inds,z);price=F(int(pw@vec),total*den*10**10)
        if price<0:archive.append(dict(label=n,margin=price))
    put(ROOT/(file.stem+"_signature.json"),dict(primal=file.name,cap=CAP,negative_retained=len(archive),families=sum(len(families(h)) for h in cubic.cubetables()),rows=archive))
    print(file.name,len(archive),[(i["label"][:15],float(i["margin"])) for i in archive[:2]],flush=True)
if __name__=="__main__":
    for name in sys.argv[1:]:scan(ROOT/(name+"_primal.npz"))
