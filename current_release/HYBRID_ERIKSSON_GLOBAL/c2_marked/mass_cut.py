"""Condition a rooted cut or paired half budget on two physical independent-set bounds."""
import os
for opt in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","MKL_NUM_THREADS"):os.environ[opt]="3"
from functools import lru_cache
import sys,itertools,math
from fractions import Fraction as F
import numpy as np
from rooted_cut import kernel,weights,search_masks
from disjoint_four import prior,ROOT,put,read
import product_check as pc

def features(t):
    masks,fs,_=kernel(t)
    return ["one"]+[c+".".join(str(masks[i]) for i in sorted(f)) for f in fs for c in ("m","c")]

def vector(key,masks,cap):
    if key=="one":return [1]*len(masks),1
    kind=key[0];s=set(map(int,key[1:].split(".")))
    assert kind in ("c","m") and s and 0 not in s and s<=set(masks) and all(a&b for a,b in itertools.combinations(s,2))
    v=[int(j in s) for j in masks]
    return (v,1) if kind=="m" else ([cap.numerator-cap.denominator*k for k in v],cap.denominator)

def components(key,b,h,I,ind):
    fam,tt,mode,sg,f,g=key.split("_");t=int(tt);assert fam=="MCT" and 0<=t<7
    masks=pc.masklist(pc.types()[4][1][t]) if ind else kernel(t)[0]
    assert set(sg)<=set("+-") and len(sg)==len(masks)
    s=np.array([1 if v=="+" else -1 for v in sg])
    if ind:
        if mode=="MC":bias,curv=-I,F(0)
        else:
            lam=F(mode);assert lam>0 and h>=8*b
            bias=(h/2-4*b)*lam/2-2*b;curv=(h/2-4*b)/(2*lam)-2*b
        coeff=(F(1,4),bias,F(1,4),curv)
    else:coeff=weights(mode,b,h,I)
    U,da=vector(f,masks,pc.cap_at(b));V,db=vector(g,masks,pc.cap_at(b))
    D=math.lcm(*(z.denominator for z in coeff))
    return t,s,np.array(U),np.array(V),da*db*40320*D,[int(z*D) for z in coeff]

@lru_cache(None)
def row(key,b,h,I,ind=False):
    t,s,u,v,den,(a,c,f,k)=components(key,b,h,I,ind)
    if ind:
        ids,flag,edge=pc.embeddings(4,t);raw=np.zeros(len(ids),dtype=object)
        for (i,j),e in zip(itertools.combinations(range(4),2),edge):
            r,q=[x for x in range(4) if x not in (i,j)]
            ss=(s[flag[:,i]]*s[flag[:,j]]).astype(object)
            w=u[flag[:,r]].astype(object)*v[flag[:,q]]+v[flag[:,r]].astype(object)*u[flag[:,q]]
            raw+=2*w*(c+k*ss+e.astype(object)*(a+f*ss))
        out=np.zeros(410,dtype=object);np.add.at(out,ids,raw)
    else:
        tab=kernel(t)[2].tocoo();prod=np.outer(s,s).astype(object)
        K=np.stack([c+k*prod,c+a+(k+f)*prod])[:,:,:,None,None]*np.outer(u.astype(object),v)[None,None,None,:,:]
        out=np.zeros(410,dtype=object);np.add.at(out,tab.row,tab.data.astype(object)*K.ravel()[tab.col])
    return out,den

def proposals(p,b,h,I):
    selected=[];tested=0
    for t in range(7):
        masks,_,tab=kernel(t);n=len(masks)
        if n>10:continue
        raw=np.asarray(p@tab).reshape(2,n,n,n,n)/40320
        feat=features(t);alpha=pc.cap_at(b);ff=[]
        for f0 in feat:
            u,da=vector(f0,masks,alpha);ff.append(np.asarray(u)/da)
        ff=np.array(ff);s=search_masks(n)
        matrices=np.einsum("eijuv,fu,gv->egfij",raw,ff,ff,optimize=True)
        for mode in ("MC","1/28","1/14","1/8","1/4","1/2"):
            a,c,f,k=map(float,weights(mode,b,h,I));E=matrices[1];M=matrices.sum(axis=0)
            P=a*E.sum(axis=(-2,-1))+c*M.sum(axis=(-2,-1))
            B=f*E+k*M;sq=(s[:,:,None]*s[:,None,:]).reshape(len(s),n*n)
            prices=P[:,:,None]+(B.reshape(len(ff),len(ff),n*n)@sq.T)
            for i,j in itertools.combinations_with_replacement(range(len(ff)),2):
                if i==0 or i==j:continue
                tested+=len(s);idx=np.argmin(prices[i,j]);pr=prices[i,j,idx]
                if pr>=-1e-14:continue
                sig="".join("+" if a>0 else "-" for a in s[idx])
                key="_".join(["MCT",str(t),mode,sig,feat[i],feat[j]])
                new=min(prices[i,0,idx],prices[j,0,idx],prices[0,0,idx])>=0
                selected.append((not new,pr,key))
    return sorted(selected)[:18],tested

def trial(tag,b,I):
    l,h=map(lambda x:F(x.replace("d","/")),tag.split("_")[1:3])
    pw,d=prior(tag);p=np.array([float(x/d) for x in pw]);candidates,count=proposals(p,b,h,I)
    res=[]
    for _,_,key in candidates:
        a,dd=row(key,b,h,I);v,dv=row(key,b,h,I,True);assert np.array_equal(a*dv,v*dd)
        pref,ff,gg=key.rsplit("_",2)
        def price(k):
            a,ds=row(k,b,h,I);return F(int(pw@a),d*ds)
        pr=price(key);single=[price(pref+"_"+f+"_"+g) for f,g in ((ff,"one"),("one",gg),("one","one"))]
        if pr<0:res.append(dict(key=key,price=pr,single=single,strict_gain=min(single)>=0))
    put(ROOT/(tag+"_masscut.json"),dict(b=b,l=l,h=h,I=I,count=count,rows=res,primal_mass=list(map(int,pw)),total=d))
    print(tag,count,len(res),sum(z["strict_gain"] for z in res),flush=True)
if __name__=="__main__":
    for tag in sys.argv[3:]:trial(tag,F(sys.argv[1]),F(sys.argv[2]))
