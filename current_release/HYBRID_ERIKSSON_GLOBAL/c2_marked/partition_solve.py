from slabs import *
from time import monotonic
def work(b,depth):
    start=monotonic();front=[(F(1243,5000),F(3197,10000),0)]
    accepted=[];open_leaves=[];cache={}
    while front and monotonic()-start<490:
        l,h,d=front.pop(0)
        if h not in cache:cache[h]=catalog(b,h)
        solve(b,l,h,cache[h])
        key="slab_"+("_".join(str(t).replace("/","d") for t in (b,l,h)))
        rec=read(ME/(key+".json"))
        if "exact" in rec:accepted.append((key,l,h,rec["exact"]));continue
        if d>=depth:open_leaves.append((key,l,h,rec.get("best")));continue
        mid=(h+l)/2
        front.extend([(l,mid,d+1),(mid,h,d+1)])
    out=dict(target=str(b),band=["1243/5000","3197/10000"],accepted=accepted,remaining=open_leaves,unprocessed=front,elapsed=monotonic()-start)
    store("partition_"+str(b).replace("/","d")+".json",out);print("result",b,len(accepted),len(open_leaves),len(front),flush=True)
if __name__=="__main__":work(F(sys.argv[1]),int(sys.argv[2]))

