"""Reconstruct the six-site geometric products from coloured adjacency alone."""
from hashlib import sha256
from itertools import combinations, permutations
from pathlib import Path
import gzip
import json
import pickle
import numpy as np
from census import OUT, SP, read, dump, sha

BOX = OUT.parent/"agent_489_boxes"
KINDS = ("1","x","xx","yy","xy","i","j","C","P")
PAIRS = list(combinations(range(6),2))

class SparseRecord:
    """State of the frozen SciPy CSR, used only for its three integer arrays."""

class ArchivedArrays(pickle.Unpickler):
    def find_class(self, module, name):
        if module.startswith("scipy.sparse.") and name=="csr_matrix":
            return SparseRecord
        return super().find_class(module,name)

def read_archive(path):
    with gzip.open(path,"rb") as source:
        return ArchivedArrays(source).load()

def verify():
    sources=[BOX/name for name in ("round3_base.pkl.gz","round3_local_products.pkl.gz","round3_box_products.py","round3_features.py")]
    graphs=read_archive(sources[0])["graphs"]
    tables=read_archive(sources[1])
    assert len(graphs)==1031 and len(tables)==45
    target={}
    for key,(row,den) in tables.items():
        assert den==2880 and tuple(row._shape)==(6,len(graphs))
        dense=np.zeros(row._shape,dtype=np.int64)
        for tag in range(6):
            lo,hi=row.indptr[tag:tag+2]
            ix=row.indices[lo:hi]
            assert len(set(map(int,ix)))==len(ix)
            dense[tag,ix]=row.data[lo:hi]
        target[key]=dense
    perm=np.array(list(permutations(range(6))),dtype=int)
    triples=list(combinations(range(6),3))
    lookup={edge:k for k,edge in enumerate(PAIRS)}
    bad_masks=[sum(1<<lookup[e] for e in combinations(t,2)) for t in triples]
    adj_ids=np.arange(1<<15,dtype=np.int64)
    triangle_free=np.ones(1<<15,dtype=bool)
    for mask in bad_masks:triangle_free &= (adj_ids & mask)!=mask
    owner=np.full(1<<21,-1,dtype=np.int16)
    comparisons=0
    for gid,(row,colors) in enumerate(graphs):
        edge=np.array([[(v>>j)&1 for j in range(6)] for v in row],dtype=np.int64)
        assert np.array_equal(edge,edge.T) and not np.diag(edge).any() and len(colors)==6 and set(colors)<={0,1}
        small=1-np.asarray(colors,dtype=np.int64)
        def pair(a,b):
            x,y=small[perm[:,a]],small[perm[:,b]]
            e=edge[perm[:,a],perm[:,b]]
            cross=x!=y
            return np.array([2*np.ones_like(x),2*x,2*x*y,2*(1-x)*(1-y),cross,e*(~cross),
                             e*(1-x)*(1-y),e*cross,e],dtype=np.int64)
        first,last=pair(0,1),pair(2,3)
        tag=2*(small[perm[:,4]]+small[perm[:,5]])+edge[perm[:,4],perm[:,5]]
        for k in range(6):
            selected=(tag==k)
            scores=first[:,selected] @ last[:,selected].T
            assert np.array_equal(scores,scores.T)
            for i,a in enumerate(KINDS):
                for j,b in enumerate(KINDS[i:],i):
                    name="geo_"+"_".join(sorted((a,b)))
                    assert int(scores[i,j])==int(target[name][k,gid]),(gid,k,name)
                    comparisons+=1
        adjacency=sum(edge[perm[:,a],perm[:,b]]<<k for k,(a,b) in enumerate(PAIRS))
        colour=sum(small[perm[:,k]]<<k for k in range(6))
        assert triangle_free[adjacency].all()
        codes=(adjacency<<6)+colour
        assert (owner[codes]==-1).all(),gid
        owner[codes]=gid
    assert (owner.reshape(-1,64)[triangle_free]>=0).all() and (owner.reshape(-1,64)[~triangle_free]==-1).all()
    assert comparisons==1031*6*45
    return {"types":len(graphs),"labeled_triangle_free_graphs":int(triangle_free.sum()),"colored_labeled_inputs":int((owner>=0).sum()),
            "ordered_permutations":len(perm),"normalizing_denominator":2880,"pair_products":len(tables),"anchor_classes":6,
            "exact_integer_entries":comparisons,"source_sha256":{p.name:sha(p) for p in sources},
            "assignment_sha256":sha256(owner.astype("<i2").tobytes()).hexdigest()}

if __name__=="__main__":
    result=verify()
    dump(OUT/"build/colored-geometric-orbits.json",result)
    print(result["colored_labeled_inputs"], result["exact_integer_entries"])
