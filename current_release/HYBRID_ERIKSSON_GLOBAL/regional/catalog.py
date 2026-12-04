from common import *
from scipy import sparse
from round3_dual import Expr
from collections import namedtuple
@lru_cache(None)
def tables():
    with gzip.open(HERE/"tables.pkl.gz","rb") as f:return pickle.load(f)
@lru_cache(None)
def primitives():
    mon,u,h,_=tables();d={f"m{t}_{k}":(v[0],v[1]) for (t,k),v in mon.items()}
    for j in range(9):d[f"u{j}"]=(sparse.csr_matrix(u[:,j,:]),720)
    for t in range(2):
        for j in range(6):d[f"h{t}_{j}"]=(sparse.csr_matrix(h[:,j,t,:]),720)
    return d

def expand(l,h,p,q):
    coeff=[F(1)]
    for base,slope in ([(-l,1)]*p+[(h,-1)]*q):
        out=[F(0)]*(len(coeff)+1)
        for k,v in enumerate(coeff):out[k]+=base*v;out[k+1]+=slope*v
        coeff=out
    return coeff
def catalog(box,mode="D",rho=F(3197,10000),target=T):
    # Each row class is a linear combination of integer orbit tables.
    lo,hi=box[0];rows={}
    if mode in ("D","E"):
        for delta,kappa in ((F(0),F(0)),(F(0),F(1,2)),(F(-1,2),F(0)),(F(1,2),F(0))):
            a=F(1,2)+delta;w=1-a;M=rho-8*target;assert M>=0
            for lam in (F(1,10),F(1,4),F(1,2),F(3,4),F(1)):
                theta=M/(M+2*w*target*lam) if M else F(1)
                A=theta*lam/2;B=1-theta;C=theta/(2*lam)
                co=[-2*target-4*target*A,-4*target*B,-2*target-4*target*C,a,w,kappa,-kappa+C/2,-delta+B/2,A/2]
                rows[f"UPT_{delta}_{kappa}_{lam}"]={f"u{j}":v for j,v in enumerate(co) if v}
    if mode=="E":
        for tag,(x,y) in enumerate(((F(1,2),F(1,2)),(F(1),(F(1,2)-lo)/(1-lo)),(F(0),F(1,2)/(1-hi)))):
            W=(x,y,F(1));d={}
            for k,(i,j) in enumerate(((0,0),(0,1),(0,2),(1,1),(1,2),(2,2))):
                d[f"h1_{k}"]=W[i]*W[j]/2;d[f"h0_{k}"]=-4*target*W[i]*W[j]
            rows[f"crown{tag}"]=d
        for t in range(5):
            for degree in range(2,7-t):
                for p in range(degree+1):
                    q=degree-p
                    coeff=expand(lo,hi,p,q)
                    rows[f"bern_{t}_{p}_{q}"]={f"m{t}_{k}":v for k,v in enumerate(coeff) if v}
    return rows

def phi_for(w):
    from round3_dual import feats,N
    own=feats()["owner"];p=np.zeros(N,dtype=np.int64);np.add.at(p,own,w["lambda_num"]);return p,int(w["den"])
def expected(p,den):
    return {k:[F(int(z),s*den) for z in m@p] for k,(m,s) in primitives().items()}
def values(co,means):
    n=len(means[next(iter(co))]);return [sum(a*means[k][i] for k,a in co.items()) for i in range(n)]
def audit(w,box):
    p,den=phi_for(w);means=expected(p,den);res={};keymin={}
    for name,co in catalog(box,"E").items():
        v=values(co,means);i=min(range(len(v)),key=v.__getitem__)
        family=name.split("_")[0];family="crown" if family.startswith("crown") else family
        negative=sum(q<0 for q in v);old=res.setdefault(family,dict(count=0,negative=0,min=None))
        old["negative"]+=negative;old["count"]+=len(v)
        if old["min"] is None or v[i]<old["min"]:old.update(min=v[i],row=name,index=i)
    # The full set of five-site atoms is the most informative sigma algebra available for one free color.
    ratios=[(v/a,i) for i,(v,a) in enumerate(zip(means["m5_1"],means["m5_0"])) if a>0]
    lo,hi=box[0];low=min(ratios);high=max(ratios)
    return dict(rows=res,fixed_x=dict(low=low,high=high,gap=high[0]-low[0],inside=lo<=low[0]<=high[0]<=hi,
        split=(low[0]+high[0])/2,active=len(ratios)))
def run():
    from round3_xy_sdp import decode,targets
    orig=targets();cases=read(ARCH/"round4_cases.json");out={}
    sources=[(p,decode(cases[read(p)["id"]]["box"])) for p in sorted(ARCH.glob("round4_primal_*_*.json"))]
    for p in sorted(ARCH.glob("round3_jointlaw_cuts_[0-9]*_*.json")):
        k=read(p)["id"];sources.append((p,orig[k]))
    for p,b in sources:
        w=read(p);out[p.name]=audit(w,b);print(w['id'],[(k,z['negative']) for k,z in out[p.name]['rows'].items()],flush=True)
    save("adversaries.json",out)
if __name__=="__main__":run()

