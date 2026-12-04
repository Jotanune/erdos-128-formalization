"""Price four-root cuts with fractional quotas and a conditional square. All promoted prices are exact."""
import os
for opt in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","MKL_NUM_THREADS"):os.environ[opt]="3"
from rooted_cut import kernel,weights,search_masks,ROOT,read,put,F
from functools import lru_cache
import sys,math,itertools
import numpy as np

def unpack(key):
    family,t,mode,q,gs,vs=key.split("_")
    assert family=="FRC4"
    t,q=int(t),int(q);g=np.array(list(map(int,gs.split("."))));v=np.array(list(map(int,vs.split("."))))
    assert q>0 and max(abs(g))<=q<=1000 and max(abs(v))<=100000 and len(g)==len(v)==len(kernel(t)[0])
    return t,mode,q,g,v

def row(key,b,h,I):
    t,mode,q,g,v=unpack(key);tab=kernel(t)[2].tocoo()
    c=weights(mode,b,h,I);D=math.lcm(*(w.denominator for w in c));aa,bb,cc,dd=[int(z*D) for z in c]
    pair=g.astype(object)[:,None]*g; vv=v.astype(object)[:,None]*v
    mass=bb*q*q+dd*pair; edge=aa*q*q+cc*pair
    Q=np.stack([mass,mass+edge])[:,:,:,None,None]*vv[None,None,None,:,:]
    raw=np.zeros(410,dtype=object);np.add.at(raw,tab.row,tab.data.astype(object)*Q.ravel()[tab.col])
    return key,raw,40320*D*q*q

def descend(B,g):
    g=g.copy()
    for _ in range(10):
        old=g.copy()
        for i in range(len(g)):
            linear=g@B[i]-B[i,i]*g[i]
            g[i]=np.clip(-linear/B[i,i],-1,1) if B[i,i]>1e-19 else (-1 if linear>=0 else 1)
        if max(abs(old-g))<1e-7:break
    return g

def proposals(p,b,h,I,limit=9):
    found={}
    for t in range(7):
        masks,_,tab=kernel(t);n=len(masks);hist=np.asarray(p@tab).reshape(2,n,n,n,n)/40320
        K=hist.sum(axis=0);E=hist[1]
        if K.sum()<1e-11:continue
        policies=search_masks(n)
        for mode in ("MC","1/28","1/14","1/8","1/4"):
            aa,bb,cc,dd=map(float,weights(mode,b,h,I));central=(aa*E+bb*K).sum(axis=(0,1));factor=cc*E+dd*K
            for init in (np.ones(n),np.zeros(n),np.array([1 if m else 0 for m in masks],dtype=float)):
                g=init.copy()
                for step in range(4):
                    M=central+np.einsum("i,j,ijkl->kl",g,g,factor,optimize=True)
                    ev,V=np.linalg.eigh((M+M.T)/2);x=V[:,0]
                    B=np.einsum("ijkl,k,l->ij",factor,x,x,optimize=True);B=(B+B.T)/2
                    z=policies[np.argmin(np.sum((policies@B)*policies,axis=1))]
                    g=min((descend(B,a) for a in (g,z,np.zeros(n))),key=lambda a:a@B@a)
                    q=32;u=np.rint(q*g).astype(int);v=np.rint(100000*x).astype(int)
                    if v[np.flatnonzero(v)[0]]<0:v=-v
                    actual=float(x@central@x+(u@B@u)/q**2);binary=float(x@central@x+z@B@z)
                    if actual< -1e-12 and binary-actual>1e-12 and np.any(abs(u)!=q):
                        key="FRC4_"+str(t)+"_"+mode+"_"+str(q)+"_"+".".join(map(str,u))+"_"+".".join(map(str,v))
                        found[key]=(actual,binary)
    return sorted(found.items(),key=lambda z:z[1][0])[:limit]

def rational_best(key,b,h,I,pw,psum):
    t,mode,q,g,v=unpack(key);n=len(v);tab=kernel(t)[2].tocoo()
    c=weights(mode,b,h,I);den=math.lcm(*(x.denominator for x in c));aa,bb,cc,dd=(int(x*den) for x in c)
    # First contract over the two free positions used for the square, then enumerate all signed cuts.
    idx=tab.col.copy();k=idx%n;idx//=n;j=idx%n;idx//=n
    pair=idx%(n*n);edge=idx//(n*n)
    coeff=pw[tab.row]*tab.data.astype(object)*v[k]*v[j]
    const=sum(coeff*(bb+edge*aa));B=np.zeros(n*n,dtype=object)
    np.add.at(B,pair,coeff*(dd+edge*cc));B=B.reshape(n,n)
    # Evaluate a quadratic over all signs by successive doubling, without a large object matmul.
    diag=sum(np.diag(B));total=np.array([diag],dtype=object)
    signs=np.array([[1]])
    for i in range(1,n):
        dot=signs@(B[i,:i]+B[:i,i])
        total=np.r_[total+dot,total-dot]
        signs=np.r_[np.c_[signs,np.ones(len(signs),int)],np.c_[signs,-np.ones(len(signs),int)]]
    norm=psum*den*40320*10**10
    return F(int(const+min(total)),norm),F(int(q*q*const+g.astype(object)@B@g),norm*q*q)

def test(tag,b,h,I):
    x=np.load(ROOT/(tag+"_primal.npz"))["primal"];p=[max(F(0),F.from_float(float(w))) for w in x]
    d=math.lcm(*(w.denominator for w in p));pw=np.asarray([int(w*d) for w in p],dtype=object);s=int(sum(pw))
    props=proposals(np.array([float(w/s) for w in pw]),b,h,I);out=[]
    for key,_ in props:
        base,val=rational_best(key,b,h,I,pw,s);_,a,n=row(key,b,h,I)
        assert val==F(int(pw@a),s*n*10**10)
        if val<0 and val<base:out.append(dict(family=key,price=val,best_binary_same_square=base))
    put(ROOT/(tag+"_fractional_root.json"),dict(b=b,h=h,I=I,primal_mass=list(map(int,pw)),mass_sum=s,count=len(out),rows=out))
    print(tag,len(out),[(float(r["price"]),float(r["best_binary_same_square"])) for r in out[:3]],flush=True)
if __name__=="__main__":
    for tag in sys.argv[2:]:
        h=F(tag.split("_")[2].replace("d","/"));test(tag,F(239,10000),h,F(sys.argv[1]))
