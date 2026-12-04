import os
for key in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","MKL_NUM_THREADS"):
    os.environ[key] = "3"
from round3_features import *
from guards import g
def build():
    gs=load()["graphs"];rowdict={}
    for gid,(adj,col) in enumerate(gs):
        _,_,X,Y,e=arrays(adj,col)
        def pair(a,b):
            ed=e[a,b];same=X[a]*X[b]+Y[a]*Y[b]
            return {"1":2*np.ones_like(ed),"x":2*X[a],"xx":2*X[a]*X[b],"yy":2*Y[a]*Y[b],"xy":1-same,
                    "i":ed*same,"j":ed*Y[a]*Y[b],"C":ed*(1-same),"P":ed}
        a=pair(0,1);b=pair(2,3);tag=2*(X[4]+X[5])+e[4,5]
        for k in a:
            for t in b:
                if k>t:continue
                key="geo_"+k+"_"+t
                if key not in rowdict:rowdict[key]=np.zeros((6,len(gs)),dtype=np.int64)
                v=(a[k]*b[t]).astype(int)
                np.add.at(rowdict[key][:,gid],tag,v)
    out={k:(sp.csr_matrix(v),2880) for k,v in rowdict.items()}
    with gzip.open(D/"round3_local_products.pkl.gz","wb") as file:pickle.dump(out,file)
@lru_cache(None)
def tables_exact():
    with gzip.open(D/"round3_local_products.pkl.gz","rb") as file:return pickle.load(file)
def geo_rows(d,b,num=float):
    a,why=g.box_params(T,A,b);x,z,i,L=b;xl,xh=x
    ll,lh=a["L"].lo,a["L"].hi;cl=a["xy"].lo*ll;ch=a["xy"].hi*lh
    bounds={"x":x,"i":(a["i"].lo,a["i"].hi),"j":(a["j"].lo,a["j"].hi),"C":(cl,ch),
            "P":(max(F(151,1000),a["i"].lo+cl),min(F(3197,20000),a["i"].hi+ch))}
    def term(k,t):return d["geo_"+"_".join(sorted((k,t)))]
    def product(q,r):return sum(num(v*w)*term(k,t) for k,v in q.items() for t,w in r.items() if v*w)
    groups=[]
    for k,(lo,hi) in bounds.items():
        factor=1/max(hi-lo,F(1,1000))
        groups.append(("interval_product_"+k,num(factor)*product({k:1,"1":-lo},{"1":hi,k:-1})))
    groups.append(("interval_product_L",num(100)*product({"C":1,"xy":-ll},{"xy":lh,"C":-1})))
    small=xh<=F(3,8)
    psi={"xx":F(3,2),"x":F(-5,4),"1":F(9,32)} if small else {"xx":F(-1,2),"x":F(1,4),"1":F(0)}
    psi["1"]+=I-T
    if g.psi_exact(xl,small)<=T:lower=upper=psi
    elif g.psi_exact(xh,small)>=T:lower=upper={"1":I}
    else:lower={"1":min(I,I+g.psi_exact(xh,small)-T)};upper=psi
    zl,zh=z
    q={key:-zl*val for key,val in lower.items()};q["j"]=1;q["yy"]=-(1-zl)*4*T
    r={key:zh*val for key,val in upper.items()};r["j"]=-1;r["yy"]=(1-zh)*4*T
    groups.append(("interval_product_z",num(1000)*product(q,r)))
    return groups
if __name__=="__main__":build()

