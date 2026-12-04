"""Products of different physical independent-set bounds inside a common four-root flag."""
import os
for opt in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","MKL_NUM_THREADS"):os.environ[opt]="3"
from independent_buy import kernel,ROOT,read,put,F
import numpy as np
from itertools import combinations_with_replacement
import math,sys

def feature(h,key,alpha):
    masks,fams,_=kernel(h);n=len(masks)
    if key=="one":return [1]*n,1
    sign,idx=key[0],int(key[1:]);s=np.zeros(n,dtype=int);s[list(fams[idx])]=1
    if sign=="m":return s,1
    assert sign=="c";return alpha.numerator-alpha.denominator*s,alpha.denominator
def coeff(h,i,j,alpha,v):
    tab=kernel(h)[2].tocoo();A,da=feature(h,i,alpha);B,db=feature(h,j,alpha);n=len(v);assert len(A)==len(B)==n
    pair=np.outer(A,B).astype(object)[:,:,None,None];q=pair*np.outer(v,v)[None,None,:,:]
    out=np.zeros(410,dtype=object);np.add.at(out,tab.row,tab.data.astype(object)*q.ravel()[tab.col%(n**4)])
    return out,da*db*40320
def test(tag,alpha):
    x=np.load(ROOT/(tag+"_primal.npz"))["primal"];p=[max(F(0),F.from_float(float(w))) for w in x]
    d=math.lcm(*(w.denominator for w in p));pw=np.asarray([int(w*d) for w in p],dtype=object);total=int(sum(pw));z=np.array([float(w/total) for w in pw]);found=[];tested=0
    for t in range(7):
        masks,fs,H=kernel(t);n=len(masks);hist=np.asarray(z@H).reshape(2,n,n,n,n).sum(axis=0)/40320
        labels=[s+str(j) for j in range(len(fs)) for s in ("c","m")]
        vals=np.stack([np.asarray(feature(t,k,alpha)[0],float)/feature(t,k,alpha)[1] for k in labels])
        mom=np.einsum("abij,ka,lb->klij",hist,vals,vals,optimize=True)
        for i,j in combinations_with_replacement(range(len(labels)),2):
            if labels[i][0]==labels[j][0]=="m" or i==j:continue
            tested+=1;M=mom[i,j];l,V=np.linalg.eigh((M+M.T)/2)
            if l[0]<-1e-12:
                v=np.rint(V[:,0]*100000).astype(np.int64)
                if v[np.flatnonzero(v)[0]]<0:v=-v
                found.append((l[0],t,labels[i],labels[j],v))
    rows=[]
    for _,t,i,j,v in sorted(found,key=lambda r:r[0])[:16]:
        def price(i,j):
            raw,den=coeff(t,i,j,alpha,v);return F(int(pw@raw),total*den*10**10)
        pair,first,second=price(i,j),price(i,"one"),price(j,"one")
        if pair<0:rows.append(dict(type=t,first=i,second=j,vector=v.tolist(),price=pair,first_price=first,second_price=second))
    put(ROOT/(tag+"_independent_products.json"),dict(cap=alpha,tested=tested,total_negative_found=len(found),primal_mass=list(map(int,pw)),mass_sum=total,rows=rows))
    print(tag,tested,len(found),sum(x["first_price"]>=0 and x["second_price"]>=0 for x in rows),flush=True)
if __name__=="__main__":
    for tag in sys.argv[2:]:test(tag,F(sys.argv[1]))
