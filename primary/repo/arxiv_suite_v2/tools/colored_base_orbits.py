"""Reconstruct every non-PSD row of the frozen base from independent ordered draws."""
from itertools import permutations
import numpy as np
from colored_square_audit import root_types,extend,encode,pairs
from colored_geometry_audit import BOX,OUT,read_archive,dump,sha

def rooted(k,n):
    lut=np.full(1<<(n+len(pairs(n))),-1,dtype=np.int32)
    orders=[tuple(range(k))+p for p in permutations(range(k,n))]
    count=0
    def add(a,c):
        nonlocal count
        if len(c)<n:
            for r,s in extend(a,c):add(r,s)
            return
        if lut[encode(a,c,range(n))]>=0:return
        for perm in orders:lut[encode(a,c,perm)]=count
        count+=1
    for a,c in root_types(k):add(a,c)
    return lut,count

def free(n):
    lut=np.full(1<<(n+len(pairs(n))),-1,dtype=np.int32)
    records=root_types(n)
    for k,(a,c) in enumerate(records):
        for p in permutations(range(n)):lut[encode(a,c,p)]=k
    return lut,len(records)

def verify():
    sources=[BOX/"round3_integer_base.pkl.gz",BOX/"round3_base.pkl.gz",
             OUT.parent/"nexus_bound/cycles/b73_xy_order6_beta/engine_xy_n6.py",
             OUT.parent/"nexus_bound/cycles/b74_order6_final/phase1_xy_repaired.py"]
    archived=read_archive(sources[0])
    graphs=read_archive(sources[1])["graphs"]
    assert len(graphs)==1031
    tables={key:v for key,v in archived.items() if isinstance(v,tuple)}
    cols=len(graphs); defs={}; out={}; degrees={}
    def setup(index,names,divs):
        lut,n=index
        for name,div in zip(names,divs,strict=True):
            defs[name]=lut;out[name]=np.zeros((n,cols),dtype=np.int64);degrees[name]=int(div)
    setup(rooted(1,5),["L_opt","L_deg"],[1,2500])
    setup(rooted(1,4),["G_nmove_0","G_nmove_1","G_cut1"],[2]*3)
    setup(rooted(1,4),[f"anc{i}" for i in range(6)],[80000]*6)
    setup(rooted(2,4),["G_cut2","G_ecut","G_enmoveA","G_enmoveB"],[2,4,2,2])
    setup(free(4),["P_H4","P_x2_H4","P_y2_H4","P_2xy_H4","P_P_H4","P_u_H4","P_i_H4","P_j_H4","P_eXY_H4"],[1]*4+[2]*5)
    setup(free(5),["P_H5","P_x_H5"],[1,1])
    setup(free(2),["E_prop","Y_prop"],[8,1])
    assert set(out)==set(tables)
    perm=np.asarray(list(permutations(range(6))),dtype=np.int64).T
    for gid,(a,c) in enumerate(graphs):
        C=np.asarray(c,dtype=np.int64)[perm];X=1-C
        M=np.array([[(v>>j)&1 for j in range(6)] for v in a],dtype=np.int64)
        E=M[perm[:,None,:],perm[None,:,:]]
        def key(ids):
            ids=tuple(ids);n=len(ids)
            return sum(C[v]<<i for i,v in enumerate(ids))+sum(E[ids[i],ids[j]]<<(n+l) for l,(i,j) in enumerate(pairs(n)))
        def add(name,keys,v):
            row=defs[name][keys];keep=row>=0
            if np.isscalar(v):v=np.full(720,v,dtype=np.int64)
            np.add.at(out[name][:,gid],row[keep],v[keep])
        k4=key(range(4));k5=key(range(5));k2=key((4,5))
        edge=E[4,5];same=(C[4]==C[5]).astype(np.int64)
        for k,v in (("H4",1),("x2_H4",X[4]*X[5]),("y2_H4",C[4]*C[5]),("2xy_H4",1-same),
                ("P_H4",edge),("u_H4",edge*X[4]*X[5]),("i_H4",edge*same),("j_H4",edge*C[4]*C[5]),
                ("eXY_H4",edge*(1-same))):
            add("P_"+k,k4,v)
        add("P_H5",k5,1);add("P_x_H5",k5,X[5])
        add("L_opt",k5,E[0,5]*(1-2*(C[0]==C[5]).astype(np.int64)))
        add("L_deg",k5,919-2500*E[0,5])
        def change(l,r):return edge*((l==r).astype(np.int64)-same)
        n4,n5,t4,t5=E[0,4],E[0,5],E[1,4],E[1,5]
        for j in (0,1):
            add("G_nmove_"+str(j),k4,change(np.where(n4,j,C[4]),np.where(n5,j,C[5])))
        add("G_cut1",k4,change(n4,n5))
        add("G_cut2",k4,change(n4|t4,n5|t5))
        add("G_ecut",k4,E[0,1]*edge*(1-(n4*t5|t4*n5)-2*same))
        for name,j in (("A",0),("B",1)):
            add("G_enmove"+name,k4,E[0,1]*change(np.where(n4,j,np.where(t4,1-j,C[4])),
                                                  np.where(n5,j,np.where(t5,1-j,C[5]))))
        for index,(a2,b2) in enumerate(((0,0),(2,0),(0,2),(2,2),(1,0),(0,1))):
            left=np.where(n4,2,np.where(X[4],a2,b2))
            right=np.where(n5,2,np.where(X[5],a2,b2))
            add("anc"+str(index),k4,left*right*(10000*edge-1956))
        s=(C[0]==C[1]).astype(np.int64);u=E[0,1]*X[0]*X[1];j=E[0,1]*C[0]*C[1];cross=E[0,1]*(1-s)
        add("E_prop",k2,4*u*C[2]*C[3]+j*(1-2*X[2])*(1-2*X[3])+2*cross*C[2]*(1-2*X[3]))
        add("Y_prop",k2,C[2]*C[3])
    detail={}
    for name,(mat,den) in tables.items():
        expected=out[name]
        if name in {"G_ecut","G_enmoveA","G_enmoveB"}:expected=expected[np.any(expected!=0,axis=1)]
        assert expected.shape==tuple(mat._shape),name
        for k,row in enumerate(expected):
            l,r=mat.indptr[k:k+2];ix=mat.indices[l:r];values=mat.data[l:r]
            assert len(set(map(int,ix)))==len(ix)
            actual=np.zeros(cols,dtype=np.int64);actual[ix]=values
            assert np.array_equal(row*den,actual*(720*degrees[name])),(name,k)
        detail[name]={"rows":len(expected),"entries":int(expected.size),"denominator":int(den)}
    return {"types":cols,"tables":detail,"entries":sum(v["entries"] for v in detail.values()),
            "source_sha256":{p.name:sha(p) for p in sources}}

if __name__=="__main__":
    result=verify()
    dump(OUT/"build/colored-base-orbits.json",result)
    print(len(result["tables"]),result["entries"])
