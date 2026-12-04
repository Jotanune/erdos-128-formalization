from portfolio import *
from round3_transfer import compiled,Fast,hull
from contextlib import redirect_stdout
import io
def init(b,p,raw,aux,fn,td):
    name=p.stem;q=td/(name+".json")
    if not q.exists():
        with redirect_stdout(io.StringIO()):w=round_archive(name,b,p)
        q.write_text(json.dumps(w,default=str),encoding="utf-8")
    return Fast(q,raw,aux,fn)
def shard(chunk):
    raw,aux=dual.data();fn=compiled(raw,aux);front=read(HERE/"frontier.json");tiles=read(ARCH/"round3_r35_tiles.json");patch=read(ARCH/"round3_patch_results.json")
    td=HERE/"retarget_sources";td.mkdir(exist_ok=True)
    by={}
    for root,boxes in front.items():
        for k,b in boxes.items():by.setdefault(k.split("/")[0],{})[k]=dual.decode(b)
    cases=sorted(by,key=lambda t:(len(by[t]),t))[chunk::2];ind=0
    cache={};out={};st=time.monotonic()
    for tile in cases:
        root=tile.split(".")[0];boxes=by[tile];m=[]
        for name,plan in (("patch_"+root,patch.get(root,{})),("tile_"+tile,tiles.get(tile,{}))):
            p=ARCH/("round3_cuts_"+name+"_any.npz")
            if not p.exists() or "box" not in plan:continue
            if name not in cache:
                try:cache[name]=init(dual.decode(plan["box"]),p,raw,aux,fn,td)
                except (AssertionError,np.linalg.LinAlgError,ValueError) as e:
                    print("template skipped",name,str(e)[:120],flush=True);cache[name]=None
            if cache[name]:m.append(cache[name])
        hits={};scores=[]
        if m:
            for k,b in boxes.items():
                eq=fn(b);cand=min((m0.top(eq),i) for i,m0 in enumerate(m));scores.append((cand[0],k))
                if cand[0]<-1e-14:hits[k]=cand[1]
        proofs=[]
        def visit(keys,model):
            if not keys:return
            b=hull(boxes[k] for k in keys);v=model.top(fn(b))
            if v<-1e-14:
                checked=model.exact(b)
                if checked:
                    proofs.append(dict(leaves=keys,box=b,certificate=model.name,bound=checked["bound"]));return
            if len(keys)==1:return
            centers=lambda k,j:sum(boxes[k][j])/2
            j=max(range(4),key=lambda j:(max(centers(k,j) for k in keys)-min(centers(k,j) for k in keys))*(16,3,640,16)[j])
            ids=sorted(keys,key=lambda k:centers(k,j));mid=len(ids)//2;visit(ids[:mid],model);visit(ids[mid:],model)
        for i,model in enumerate(m):visit([k for k,j in hits.items() if j==i],model)
        out[tile]=dict(examined=len(boxes),templates=[mm.name for mm in m],nearest=sorted(scores)[:3],proofs=proofs)
        save(f"retarget_{chunk}.json",out);num=sum(len(p["leaves"]) for p in proofs);ind+=num
        print(tile,len(boxes),num,ind,round(time.monotonic()-st),flush=True)
if __name__=="__main__":shard(int(sys.argv[1]))
