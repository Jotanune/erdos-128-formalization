from setup import *
from round3_features import feats
from functools import lru_cache
def generate():
    data=read(H/"audit"/"bridge_tables.json");lut=np.full(1<<21,-1,dtype=np.int16)
    codes=feats()["codes"]
    lut[np.fromiter(codes,dtype=np.int32)]=np.fromiter(codes.values(),dtype=np.int16)
    p=list(itertools.combinations(range(8),2));keep=[[j for j in range(8) if j not in s] for s in p]
    six=list(itertools.combinations(range(6),2));per=np.asarray(list(itertools.permutations(range(8))),dtype=np.uint8)
    masks=np.arange(256,dtype=np.int32);bits=((masks[:,None]>>np.arange(8))&1).astype(np.int16)
    colors=np.stack([bits[:,k]@(1<<np.arange(6)) for k in keep],axis=1)
    freecolors=np.stack([bits[:,i]+bits[:,j] for i,j in p],axis=1)
    gids=[];reps=[];multiplicity=[];projs=[];events=[]
    for h,code in enumerate(data["graph8_masks"]):
        g=np.zeros((8,8),dtype=np.int16)
        for k,(i,j) in enumerate(p):g[i,j]=g[j,i]=(code>>k)&1
        deg=g.sum(axis=0);au=per[np.all(deg[per]==deg[None,:],axis=1)]
        for i,j in p:
            au=au[g[au[:,i],au[:,j]]==g[i,j]]
        # Quotient on all colorings under actual graph automorphisms.
        unseen=set(range(256));selected=[]
        while unseen:
            r=min(unseen);orbit=np.unique(bits[r,au]@(1<<np.arange(8)))
            assert all(int(x) in unseen for x in orbit)
            unseen.difference_update(map(int,orbit));selected.append(r);multiplicity.append(len(orbit))
        gm=np.array([sum(int(g[k[i],k[j]])<<a for a,(i,j) in enumerate(six)) for k in keep])
        ed=np.array([g[i,j] for i,j in p]);tags=lut[(colors[selected]<<15)+gm]
        assert np.min(tags)>=0
        un=np.array(data["color_to_plain"])[tags]
        for q in un:
            assert np.array_equal(np.bincount(q,minlength=38),data["counts"][h])
        projs.extend(tags);events.extend(2*freecolors[selected]+ed);gids.extend([h]*len(selected));reps+=selected
    n=len(reps);assert sum(multiplicity)==410*256
    name=HERE/"colored8.npz"
    np.savez_compressed(name,gid=np.array(gids,dtype=np.int16),mask=np.array(reps,dtype=np.uint8),mult=np.array(multiplicity,dtype=np.uint16),
        six=np.array(projs,dtype=np.int16),pair=np.array(events,dtype=np.uint8))
    save("types.json",dict(types=n,six_types=1031,graphs=410,assignments=sum(multiplicity),six_subsets=28,sha256=sha(name),
         color="X=1, Y=0",events="2*number of X in complement pair plus edge indicator",order="lexicographic missing pair"))
    print(n,flush=True)
if __name__=="__main__":generate()

