"""Rebuild all upper triangular flag products from ordered six-site observations."""
from collections import Counter
from itertools import permutations, combinations
from functools import lru_cache
from math import factorial
from pathlib import Path
import numpy as np
from colored_geometry_audit import BOX, OUT, read_archive, dump, sha

@lru_cache(maxsize=None)
def pairs(n):
    return tuple(combinations(range(n),2))

def encode(adj,col,order):
    n=len(order)
    edges=sum((adj[order[i]]>>order[j]&1)<<p for p,(i,j) in enumerate(pairs(n)))
    return (edges<<n)+sum(col[v]<<i for i,v in enumerate(order))

def extend(adj,col):
    n=len(col)
    for mask in range(1<<n):
        if any((mask>>i)&1 and mask&adj[i] for i in range(n)):continue
        row=tuple(a+(((mask>>i)&1)<<n) for i,a in enumerate(adj))+(mask,)
        for colour in (0,1):yield row,(*col,colour)

def root_types(k):
    current=[((),())]
    for size in range(1,k+1):
        output=[];seen=set()
        orders=tuple(permutations(range(size)))
        for adj,col in current:
            for a,c in extend(adj,col):
                code=encode(a,c,range(size))
                if code in seen:continue
                seen.update(encode(a,c,o) for o in orders)
                output.append((a,c))
        current=output
    return current

def lookup(k):
    m=(6+k)//2
    roots=root_types(k)
    types=np.full(1<<(k+len(pairs(k))),-1,dtype=np.int16)
    flags=np.full(1<<(m+len(pairs(m))),-1,dtype=np.int16)
    orders=[tuple(range(k))+p for p in permutations(range(k,m))]
    widths=[]
    for t,(a,c) in enumerate(roots):
        types[encode(a,c,range(k))]=t
        size=0
        def walk(a,c):
            nonlocal size
            if len(c)<m:
                for r,s in extend(a,c):walk(r,s)
            else:
                code=encode(a,c,range(m))
                if flags[code]>=0:return
                for p in orders:flags[encode(a,c,p)]=size
                size+=1
        walk(a,c)
        widths.append(size)
    return types,flags,widths

def verify():
    sources=[BOX/"round3_integer_base.pkl.gz",BOX/"round3_base.pkl.gz",
             OUT.parent/"nexus_bound/cycles/b73_xy_order6_beta/engine_xy_n6.py",
             OUT.parent/"nexus_bound/cycles/b71_flag_algebra/test_2color_n5.py"]
    blocks=read_archive(sources[0])["PSD"]
    graphs=read_archive(sources[1])["graphs"]
    assert len(graphs)==1031 and len(blocks)==63
    six=np.array(list(permutations(range(6))),dtype=np.int16)
    offset=0;cells=0;nonzero=0;details={}
    for k in (0,2,4):
        types,flags,widths=lookup(k);tail=(6-k)//2;m=k+tail
        factor=factorial(tail)**2;den=720//factor
        root=six[:,:k];left=six[:,:m];right=np.concatenate([root,six[:,m:]],axis=1)
        # Sparse comparison still checks each implicit zero. Every emitted row
        # and every nonzero recomputed count belongs to a unique column.
        archived=[{} for _ in graphs];local_cells=0
        for t,width in enumerate(widths):
            n,divisor,mat=blocks[offset+t]
            assert n==width and divisor==den and tuple(mat._shape)==(n*(n+1)//2,len(graphs))
            ai,bi=np.triu_indices(n)
            for q,(i,j) in enumerate(zip(ai,bi)):
                low,high=mat.indptr[q:q+2]
                for gid,val in zip(mat.indices[low:high],mat.data[low:high]):
                    if val:
                        code=(t<<16)+(int(i)<<8)+int(j)
                        assert code not in archived[gid] and val>0
                        archived[gid][code]=int(val)*factor
            local_cells+=mat._shape[0]*mat._shape[1]
        for gid,(row,col) in enumerate(graphs):
            e=np.array([[(v>>i)&1 for i in range(6)] for v in row],dtype=np.int64)
            colors=np.asarray(col,dtype=np.int64)
            def codes(order):
                n=order.shape[1]
                raw=np.zeros(len(order),dtype=np.int64)
                for i in range(n):raw+=colors[order[:,i]]<<i
                for bit,(i,j) in enumerate(pairs(n)):raw+=e[order[:,i],order[:,j]]<<(n+bit)
                return raw
            group=types[codes(root)].astype(np.int64)
            keep=group>=0
            f=flags[codes(left)].astype(np.int64);g=flags[codes(right)].astype(np.int64)
            assert np.all(f[keep]>=0) and np.all(g[keep]>=0)
            all_pairs=(group[keep]<<16)+(f[keep]<<8)+g[keep]
            counter=dict(zip(*np.unique(all_pairs,return_counts=True)))
            assert all(counter.get((code&~65535)+((code&255)<<8)+((code>>8)&255))==count for code,count in counter.items())
            upper={int(code):int(v) for code,v in counter.items() if ((code>>8)&255)<=(code&255)}
            assert archived[gid]==upper,(k,gid)
            nonzero+=len(upper)
        details[str(k)]={"root_classes":len(widths),"extensions":tail,"denominator":den,"integer_entries":int(local_cells)}
        cells+=local_cells;offset+=len(widths)
    assert offset==len(blocks)
    return {"six_types":len(graphs),"psd_blocks":offset,"cells":int(cells),"nonzero":nonzero,"orders":details,
            "source_sha256":{p.name:sha(p) for p in sources}}

if __name__=="__main__":
    d=verify()
    dump(OUT/"build/colored-square-orbits.json",d)
    print(d["psd_blocks"],d["cells"],d["nonzero"])
