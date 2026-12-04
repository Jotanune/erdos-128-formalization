from common import *
from dataclasses import dataclass
from functools import lru_cache

@lru_cache(None)
def tables(k):
    t,ti=k
    return sparse.load_npz(D/("hist_"+kkey(t,ti)+".npz")).tocsr()
def candidates(vp,t):
    # A nonzero attachment signature pins each vertex in at least one independent neighborhood.
    n=len(vp);ans={0}
    for size in range(1,min(5,n)):
        for ss in itertools.combinations(range(1,n),size):
            if all(vp[a]&vp[b] for a,b in itertools.combinations(ss,2)):ans.add(sum(1<<a for a in ss))
    for j in range(t):ans.add(sum(1<<i for i,p in enumerate(vp) if p>>j&1))
    if n>=11:return sorted(ans,key=lambda v:(-v.bit_count(),v))[:24]+[0]+[1<<i for i in range(1,n)]
    return sorted(ans)
def group_ids(n,I,J):
    cat=np.array([0 if I>>i&1 else 1 if J>>i&1 else 2 for i in range(n)],dtype=np.int16)
    return (27*cat[:,None,None,None]+9*cat[None,:,None,None]+3*cat[None,None,:,None]+cat[None,None,None,:]).ravel()
@lru_cache(None)
def price(alpha,gamma,sgn,law,beta):
    # Edge counted once. All homogeneous terms have four extra independent samples.
    f=np.array([alpha,gamma,F(0)],dtype=object); r=np.array([F(0),F(0),F(1)],dtype=object)
    q=F(1,2)-f
    base=f if sgn=="p" else 1-f
    sign=1 if sgn=="p" else -1
    vs=[];bs=[]
    for edge,i,j,k,l in itertools.product(range(2),range(3),range(3),range(3),range(3)):
        u=edge*base[i]*base[j]/2
        cross=sign*edge*(base[i]*r[j]+r[i]*base[j])/2
        inside=edge*r[i]*r[j]/2
        if law=="P":v=u*r[k]*r[l]+cross*q[k]*r[l]+inside*q[k]*q[l];bb=r[k]*r[l]
        else:v=u*r[k]+cross*q[k]+C*q[i]*q[j]*q[k];bb=r[k]
        vs.append(v-beta*bb);bs.append(bb)
    den=math.lcm(*(x.denominator for x in vs))
    return np.array([int(x*den) for x in vs],dtype=np.int64),den,np.array(bs,dtype=float)
@lru_cache(None)
def price_matrix(beta,regional):
    ans=[]
    for alpha,gamma in itertools.product([F(i,4) for i in range(5)],repeat=2):
        if regional:
            if max(alpha+gamma,2-alpha-gamma)*F(919,2500)>F(1,2):continue
        elif alpha+gamma!=1:continue
        for sign,law in itertools.product("pm",("P","C")):
            v,den,bb=price(alpha,gamma,sign,law,beta)
            ans.append(((str(alpha),str(gamma),sign,law),v/den,bb))
    return [x[0] for x in ans],np.stack([x[1] for x in ans]),np.stack([x[2] for x in ans])
def scan(w,beta,specs=None,regional=False):
    ans=[]
    desc,M,B=price_matrix(beta,regional)
    if specs is None:specs=types()
    for t,ti,ta in specs:
        vp=masks(ta);n=len(vp)
        h=np.asarray(tables((t,ti)).T@w).ravel()/40320
        hh=h[:n**4];ee=h[n**4:];cats=candidates(vp,t);tops=[]
        for ai,I in enumerate(cats):
            for J in cats[ai:]:
                if I&J:continue
                idx=group_ids(n,I,J)
                three=np.r_[np.bincount(idx,weights=hh,minlength=81),np.bincount(idx,weights=ee,minlength=81)]
                cost=M@three;bcoef=B@three
                ratios=np.divide(cost,bcoef,out=np.ones_like(cost),where=bcoef>1e-14)
                ix=ratios.argmin()
                item=dict(t=t,ti=ti,I=I,J=J,alpha=desc[ix][0],gamma=desc[ix][1],sign=desc[ix][2],law=desc[ix][3],slack=float(cost[ix]),margin=float(ratios[ix]),bound=float(beta)+float(ratios[ix]),regional=regional)
                tops.append(item)
        tops.sort(key=lambda z:z["margin"]);ans+=tops[:5]
    return sorted(ans,key=lambda z:z["margin"])
def vector(row,beta):
    t,ti=row["t"],row["ti"];n=len(masks(graphs()[t][1][ti]));idx=group_ids(n,row["I"],row["J"])
    v,den,_=price(F(row["alpha"]),F(row["gamma"]),row["sign"],row["law"],beta)
    return tables((t,ti))@np.r_[v[idx],v[idx+81]],den*40320
def exact_dstar(r,beta):
    w=weights();v,den=vector(r,beta);return sum(x*int(y) for x,y in zip(w,v))/(den*sum(w))
if __name__=="__main__":
    start=time.monotonic();wei=np.array(weights(),dtype=float);wei/=sum(wei);rec={}
    for reg in (False,True):
        z=scan(wei,T,regional=reg)
        for row in z[:6]:row["exact_normalized_slack"]=str(exact_dstar(row,T))
        rec[str(reg)]=z
        print(reg,z[0],flush=True)
    write("separation.json",dict(seconds=time.monotonic()-start,scan=rec))

