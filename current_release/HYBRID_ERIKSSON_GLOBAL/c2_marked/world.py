"""Physical rows independent of the existence of a cheap or expensive cut."""
from slabs import *
from time import monotonic
def run(b,levels):
    st=monotonic();front=[(8*b,F(1243,5000),0),(F(3197,10000),F(2,5),0),(F(2,5),F(1,2),0)]
    accepted=[];opened=[];cache={}
    while front and monotonic()-st<510:
        l,h,dep=front.pop(0)
        if h not in cache:
            cache[h]={k:v for k,v in catalog(b,h).items() if k[0] not in ("mincut","cut_R")}
        # Never label the output as an inherited conditional slab.
        g=solve.__globals__;old=g["store"]
        def write_world(name,rec):
            rec=dict(rec,scope="all finite weighted triangle-free graphs in this individual density interval, without a lower bound on any cut",need_cut_floor=False)
            old("world_"+name,rec)
        g["store"]=write_world
        try:solve(b,l,h,cache[h])
        finally:g["store"]=old
        name="world_slab_"+"_".join(str(x).replace("/","d") for x in (b,l,h));result=read(ME/(name+".json"))
        if "exact" in result:accepted.append((name,l,h,result["exact"]));continue
        if dep>=levels:opened.append((name,l,h,result.get("best")));continue
        mid=(h+l)/2;front.extend([(l,mid,dep+1),(mid,h,dep+1)])
    store("world_frontier_"+str(b).replace("/","d")+".json",dict(target=b,accepted=accepted,remaining=opened,unprocessed=front))
if __name__=="__main__":run(F(sys.argv[1]),int(sys.argv[2]))

