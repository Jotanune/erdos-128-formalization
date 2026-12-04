from partition_c3 import *
import degree_disintegration as deg
from scipy.optimize import linprog
from time import monotonic
def work(b,l,h):
    st=monotonic();base=catalog(b,h);extra=set()
    for z in imported():
        if z["family"].startswith(("BAL_","ARMS_")):extra.add(z["family"])
    for name in sorted(extra):
        if name.startswith("BAL_"):
            _,y,ell,a,k,sg=name.split("_")
            if bal.coeff_bal(b,F(ell),int(a),int(k),l/2,h/2) is None:continue
            _,v,den=bal.regenerate_bal(name,b,l/2,h/2)
        else:_,v,den=arm.regenerate(name,b,h/2)
        base[(name,)]=(v[:,None],(F(1),),den)
    with np.load(ME/"degree_disintegration.npz") as f:N=f["mass"];W=f["wedge"];E=f["edge"]
    # Partition by degree variance, using an affine tangent to rho^2 and the known packet width.
    # V0=mu2-2*rho*r+r^2. It lies between 0 and M*hi-2*r*lo+r^2 for d<=M.
    r=(h+l)/2;bound=F(2,5)*h-2*r*l+r*r
    edges=sorted(set([0,F(1,10000),F(1,2000),F(1,500),F(1,200),F(1,100),bound]));edges=[z for z in edges if z<=bound]
    prefix="degree"+str(b).replace("/","d")+"_"+str(l).replace("/","d")+"_"+str(h).replace("/","d")
    report=[]
    for i,(lo,hi) in enumerate(zip(edges,edges[1:])):
        rows=dict(base)
        for k in range(14):
            A=np.stack((W[:,k],E[:,k],N[:,k]),axis=1)
            rows[("Vlow",k)]=(A,(F(1),-2*r,r*r-lo),168)
            rows[("Vhigh",k)]=(A,(-F(1),2*r,hi-r*r),168)
        original=slabs.store;key=prefix+"_"+str(i)
        def put(name,rec): original(key+".json",dict(rec,V=[str(lo),str(hi)],r=str(r)))
        slabs.store=put
        try:solve(b,l,h,rows)
        finally:slabs.store=original
        data=read(ME/(key+".json"));report.append(dict(key=key,V=[lo,hi],maximum=data.get("best"),exact=data.get("exact")))
    store(prefix+"_summary.json",dict(target=b,l=l,h=h,report=report,seconds=monotonic()-st))
if __name__=="__main__":work(*(F(s) for s in sys.argv[1:]))

