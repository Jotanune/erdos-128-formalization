from slabs import *
import slabs
from time import monotonic
import importlib
sys.path.insert(0,str(H/"c2_physical"/"next"))
import library as arm
import balanced as bal
old_fetch=slabs.fetch
def imported():
    ans=old_fetch()
    for path in sorted((C/"ratchet").glob("c3w*_dual.json")):ans.extend(read(path))
    return ans
slabs.fetch=imported
def partition(b,depth):
    start=monotonic();front=[(F(1243,5000),F(3197,10000),0)]
    accepted=[];opened=[];base={}
    extra=set()
    for z in imported():
        if z["family"].startswith(("BAL_","ARMS_")):extra.add(z["family"])
    # These signs were found on older adversaries. They are merely choices of deterministic cuts.
    for source in (H/"c2_physical"/"next").glob("*balanced.json"):
        rec=read(source);extra.update(k for k in rec.get("labels",[]) if isinstance(k,str) and k.startswith("BAL_")) if isinstance(rec,dict) else None
    while front and monotonic()-start<555:
        lo,hi,d=front.pop(0)
        if hi not in base:base[hi]=catalog(b,hi)
        rs=dict(base[hi])
        for name in sorted(extra):
            if name.startswith("BAL_"):
                _,h,ell,a,k,sg=name.split("_")
                if bal.coeff_bal(b,F(ell),int(a),int(k),lo/2,hi/2) is None:continue
                _,v,den=bal.regenerate_bal(name,b,lo/2,hi/2)
            else:_,v,den=arm.regenerate(name,b,hi/2)
            rs[(name,)]=(v[:,None],(F(1),),den)
        original=slabs.store
        def put(name,r):original("c3_"+name,r)
        slabs.store=put
        try:solve(b,lo,hi,rs)
        finally:slabs.store=original
        name="c3_slab_"+"_".join(str(t).replace("/","d") for t in (b,lo,hi));rec=read(ME/(name+".json"))
        if "exact" in rec:accepted.append((name,lo,hi,rec["exact"]));continue
        if d>=depth:opened.append((name,lo,hi,rec.get("best")));continue
        mid=(lo+hi)/2;front.extend([(lo,mid,d+1),(mid,hi,d+1)])
    store("partition_c3_"+str(b).replace("/","d")+".json",dict(target=b,band=["1243/5000","3197/10000"],accepted=accepted,remaining=opened,unprocessed=front,elapsed=monotonic()-start))
    print("C3",b,len(accepted),len(opened),len(front),flush=True)
if __name__=="__main__":partition(F(sys.argv[1]),int(sys.argv[2]))

