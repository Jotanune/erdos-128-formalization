"""Reconstruct the auxiliary four- and five-site laws from labelled adjacency and the mark."""
from fractions import Fraction as F
from itertools import combinations, permutations
from math import factorial
import numpy as np
from colored_geometry_audit import BOX,OUT,read_archive,dump,sha

T,C=F(489,20000),F(163,500)

def observed(adj,colors,perm):
    n=len(colors)
    X=(1-np.asarray(colors,dtype=np.int64))[perm]
    E=np.array([[(v>>j)&1 for j in range(n)] for v in adj],dtype=np.int64)[perm[:,None,:],perm[None,:,:]]
    return X,E

def encode(X,E):
    n=len(X)
    e=sum(E[i,j]<<k for k,(i,j) in enumerate(combinations(range(n),2)))
    return e+(sum(X[i]<<i for i in range(n))<<(n*(n-1)//2))

def projection(ref,raw,graphs,n):
    luts={}
    small=np.array(list(permutations(range(n))),dtype=np.int64).T
    for i,(a,c) in enumerate(ref["graphs"]):
        codes=encode(*observed(a,c,small))
        for code in codes:assert luts.setdefault(int(code),i)==i
    mat,den=raw[f"P_H{n}"]
    dense=np.zeros(mat._shape,dtype=np.int64)
    for i in range(mat._shape[0]):
        a,b=mat.indptr[i:i+2];ix=mat.indices[a:b];assert len(set(ix.tolist()))==len(ix)
        dense[i,ix]=mat.data[a:b]
    six=np.array(list(permutations(range(6))),dtype=np.int64).T
    for gid,(a,c) in enumerate(graphs):
        X,E=observed(a,c,six)
        codes=encode(X[:n],E[:n,:n])
        ids=[luts[int(k)] for k in codes]
        assert np.array_equal(den*np.bincount(ids,minlength=len(dense)),720*dense[:,gid])
    return {"marginal_types":len(dense),"entries":int(dense.size),"labelled":len(luts),"denominator":int(den)}

def verify():
    sources=[BOX/name for name in ("round3_base.pkl.gz","round3_integer_base.pkl.gz","round3_alt.pkl.gz",
             "round3_integer_alt.pkl.gz","round3_integer_cuts.pkl.gz","round3_alternation.py","round3_ycuts.py")]
    graphs=read_archive(sources[0])["graphs"];raw=read_archive(sources[1])
    refs=read_archive(sources[2]);plain=read_archive(sources[3]);cuts=read_archive(sources[4])
    result={}
    for n,ref,original,extra in zip((5,4),refs,plain,cuts):
        table=extra["rows"];p=np.array(list(permutations(range(n))),dtype=np.int64).T
        assert np.array_equal(ref["owner"],original["owner"]) and np.array_equal(ref["owner"],extra["owner"])
        for k,(nums,d) in original["rows"].items():
            vs,den=table[k];assert np.array_equal(nums*den,vs*d)
        observed_keys=set();entries=0;valid=0;dictionary={}
        grouping=[set() for _ in ref["graphs"]]
        for idx,(owner,mask) in enumerate(zip(ref["owner"],ref["marks"])):
            owner=int(owner);mask=int(mask)
            a,col=ref["graphs"][owner]
            X,E=observed(a,col,p);Y=1-X;M=(mask>>p)&1;R=Y-M
            assert np.all(R>=0)
            codes=encode(X,E);masks=sum(M[i]<<i for i in range(n))
            for code,mark in zip(codes,masks):
                assert dictionary.setdefault((int(code),int(mark)),idx)==idx
            grouping[owner].update(int(m) for c,m in zip(codes,masks) if c==codes[0])
            def check(key,*terms):
                nonlocal entries
                q=sum(F(k)*int(v.sum()) for k,v in terms)/factorial(n)
                nums,d=table[key]
                assert q==F(int(nums[idx]),int(d)),(n,idx,key,q)
                observed_keys.add(key);entries+=1
            if n==5:
                for who,sign,name in ((M,1,"core"),(R,-1,"outside")):
                    for side,refside in enumerate((X,M,R)):
                        for ed in (0,1):
                            v=who[0]*refside[2]*(E[0,2]==ed)*X[1]
                            check(name+str(side)+str(ed),(sign,v*E[0,1]),(-F(2*sign,5),v))
                v=X[2]*M[0]*M[1]*E[0,1]
                check("core_cut",(F(1,10),v),(-F(1,2),v*(1-E[0,2])*(1-E[1,2])))
                continue
            e=E[0,1];K=1-2*M;Z=1-M
            check("smaller",(1,R[0]-M[0]))
            for i,L in enumerate((X,M,R)):
                for j,H in enumerate((X,M,R)):
                    for ed in (0,1):
                        tail=L[2]*H[3]*(E[2,3]==ed)
                        for name,price in (("BCL",F(2,47)),("lowBCL",F(1,25))):
                            check(f"{name}{i}{j}{ed}",(price,tail*Y[0]*Y[1]),(-F(1,2),tail*e*(M[0]*M[1]+R[0]*R[1])))
            cubic=K[0]*K[1]*K[2]
            check("altcutX",(F(1,2),M[0]*M[1]*e*Z[2]),(-T,Z[2]),(F(1,2),K[2]*M[0]*Z[1]*e),(C/8,cubic))
            check("altcutY",(F(1,2),Z[0]*Z[1]*e*(Z[2]-K[2])),(-T,Z[2]),(C/8,cubic))
            for tag,U,V in (("A",M,R),("B",R,M)):
                new=X+U
                check("global"+tag,(F(1,2),e*((new[0]==new[1]).astype(np.int64)-(X[0]==X[1]))))
                for i,H in enumerate((X,M,R)):
                    for ed in (0,1):
                        guard=U[0]*H[2]*(E[0,2]==ed)
                        check(f"yflip{tag}{i}{ed}",(1,guard*e*(V[1]-U[1])))
            def within(g):return e*g[0]*g[1]
            def across(f,g):return e*(f[0]*g[1]+f[1]*g[0])
            for s in range(3):
                t=5-10*X-s*M
                plus=100*within(X)+10*s*across(X,M)+s*s*within(M)
                minus=(10-s)**2*within(M)+10*(10-s)*across(M,R)+100*within(R)
                for tag,base,price in (("plus",plus,10*across(X,R)+s*across(M,R)),
                                       ("minus",minus,-(10-s)*across(M,R)-20*within(R))):
                    bill=(base*R[2]+t[2]*price)
                    for i,H in enumerate((X,M,R)):
                        check(f"yc{s}_{tag}_{i}",(F(1,200),bill*H[3]),(-T,R[2]*H[3]),(C/1000,t[0]*t[1]*t[2]*H[3]))
                    check(f"yp{s}_{tag}",(F(1,200),bill*R[3]+t[2]*t[3]*within(R)),(-T,R[2]*R[3]))
        assert dictionary==ref["mapping"]
        for gid,(adj,col) in enumerate(ref["graphs"]):
            X,E=observed(adj,col,p)
            has_pentagon=(n==5 and np.any(E[0,1]*E[1,2]*E[2,3]*E[3,4]*E[4,0]))
            possible={m for m in range(1<<n) if all(not(m>>i&1) or col[i]==1 for i in range(n)) and not(has_pentagon and m==31)}
            assert possible==grouping[gid]
            valid+=len(possible)
        assert observed_keys==set(table) and entries==len(table)*len(extra["owner"])
        result[str(n)]={**projection(ref,raw,graphs,n),"marked_types":len(extra["owner"]),
                        "admissible_masks":valid,"labelled_marked":len(dictionary),"rows":len(table),"entries_marked":entries}
    return {"source_sha256":{p.name:sha(p) for p in sources},"projections":result}

if __name__=="__main__":
    data=verify();dump(OUT/"build/colored-projection-orbits.json",data);print(data["projections"])
