from partition_c3 import *
from pathlib import Path
from time import monotonic
def run(b,lo,hi,rounds):
    begin=monotonic();base=catalog(b,hi);extra=sorted(set(z["family"] for z in imported() if z["family"].startswith(("BAL_","ARMS_"))))
    for name in extra:
        if name.startswith("BAL_"):
            _,y,ell,a,k,sg=name.split("_")
            if bal.coeff_bal(b,F(ell),int(a),int(k),lo/2,hi/2) is None:continue
            _,v,den=bal.regenerate_bal(name,b,lo/2,hi/2)
        else:_,v,den=arm.regenerate(name,b,hi/2)
        base[(name,)]=(v[:,None],(F(1),),den)
    gram=repo()[0];trace=[];tag="gs_"+"_".join(str(v).replace("/","d") for v in (b,lo,hi));checkpoint=ME/(tag+"_bank.json")
    def add(f,v):
        t,j=f;ident=("gram_"+str(t)+"_"+str(j),"S",tuple(v),(F(1),))
        if ident in base:return False
        z=np.array(v,dtype=np.int64);assert max(abs(z))<=100000
        ar=gram[t,j]@(z[:,None]*z[None,:]).ravel();base[ident]=(ar[:,None],(F(1),),40320)
        return True
    inbox=[]
    if checkpoint.exists():
        inbox=read(checkpoint);[add(tuple(f),v) for f,v in inbox]
    for i in range(rounds):
        if monotonic()-begin>400:break
        cap={};o=slabs.store;lp=slabs.linprog
        def put(name,rec):cap.update(rec)
        def spy(*a,**kw):
            ans=lp(*a,**kw)
            if ans.success:cap["point"]=ans.x[:410].copy()
            return ans
        slabs.store=put;slabs.linprog=spy
        try:solve(b,lo,hi,base)
        finally:slabs.store=o;slabs.linprog=lp
        point=cap.pop("point",None);trace.append(dict(it=i,upper=cap.get("best"),n=len(base)));print("pricing",i,trace[-1],flush=True)
        if "exact" in cap:store(tag+".json",cap);break
        if point is None:break
        seeds=[]
        for f,primitive in gram.items():
            n=math.isqrt(primitive.shape[1]);M=np.asarray(point@primitive).reshape(n,n)/40320;M=(M+M.T)/2
            e,V=np.linalg.eigh(M);sigma=max(abs(M).max(),1e-14)
            for x,v in zip(e[:6],V.T[:6]):
                if x>=-1e-7*sigma:break
                z=np.rint(v*100000).astype(np.int64)
                if z[np.flatnonzero(z)[0]]<0:z=-z
                seeds.append((x/sigma,f,z.tolist()))
        for _,f,z in sorted(seeds,key=lambda w:w[0])[:100]:
            if add(f,z):inbox.append([list(f),z])
        store(checkpoint.name,inbox)
        if not seeds:break
    store(tag+"_trace.json",dict(target=b,range=[lo,hi],seconds=monotonic()-begin,iterations=trace,extra_squares=len(inbox)))
if __name__=="__main__":run(*(F(v) for v in sys.argv[1:4]),int(sys.argv[4]))

