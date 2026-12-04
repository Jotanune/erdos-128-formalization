"""Independent enumeration of labelled colors, color-fiber minima, disjoint iid identities."""
import os
for key in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","MKL_NUM_THREADS"):os.environ[key]="3"
from pathlib import Path
from itertools import permutations, combinations, combinations_with_replacement
from collections import Counter
import gzip, pickle, json, math, hashlib
from fractions import Fraction as F
import numpy as np
h=Path(__file__).resolve().parent
load=lambda p: json.loads(p.read_bytes())
ed=lambda n:list(combinations(range(n),2))
P6,P8=ed(6),ed(8)
keep=np.array([[k for k in range(8) if k not in pair] for pair in P8])
def digest(path): return hashlib.sha256(path.read_bytes()).hexdigest()
def lookup():
    with gzip.open(h.parents[1]/"agent_489_boxes"/"round3_base.pkl.gz","rb") as stream: reps=pickle.load(stream)["graphs"]
    table=np.full(2**21,-1,np.int32)
    perms=np.array(list(permutations(range(6))))
    for idx,(edges,colors) in enumerate(reps):
        matrix=np.array([[(v>>j)&1 for j in range(6)] for v in edges])
        labels=sum(matrix[perms[:,i],perms[:,j]]<<bit for bit,(i,j) in enumerate(P6))
        tags=sum((np.asarray(colors)[perms[:,i]]==0).astype(int)<<(i+15) for i in range(6))
        ids=np.unique(tags+labels)
        assert np.all(table[ids]==-1)
        table[ids]=idx
    return table
def keys(values,weights):
    result=Counter()
    for row,w in zip(np.sort(values,axis=1),weights):
        result[row.astype('<u2').tobytes()]+=int(w)
    return result
def verify():
    ref=load(h.parent/"audit"/"bridge_tables.json");lut=lookup()
    laws={}
    for k in ("leaf7_0","43","leaf82_0","pilot1"):
        d=load(h/("pair_"+k+".json"));q=d["plain8"];p=d["colored6"];n=d["den6"]
        assert min(q+p)>=0 and n==sum(p)==28*sum(q)==28*d["den8"]
        plain=np.zeros(38,dtype=np.int64);np.add.at(plain,ref["color_to_plain"],p)
        assert np.array_equal(plain,np.array(q)@np.array(ref["counts"]))
        price=load(h/("price_"+k+".json"))["witness"]
        laws[k]=(p,q,n,np.array(p)==0,np.asarray(price["six"]),price,[],[])
    lab=np.array([[(r>>i)&1 for i in range(8)] for r in range(256)])
    colcodes=(lab[:,keep]*(1<<np.arange(15,21))).sum(axis=2)
    freecolors=np.array([lab[:,i]+lab[:,j] for i,j in P8]).T
    with np.load(h/"colored8.npz") as file:
        ids=file["gid"];projs=file["six"];events=file["pair"];masks=file["mask"];mult=file["mult"]
    for ix,mask in enumerate(ref["graph8_masks"]):
        matrix=np.zeros((8,8),int)
        for t,(i,j) in enumerate(P8):matrix[i,j]=matrix[j,i]=(mask>>t)&1
        ecode=sum(matrix[keep[:,i],keep[:,j]]<<t for t,(i,j) in enumerate(P6))
        types=lut[colcodes+ecode];assert types.min()>=0
        pair=freecolors*2+np.array([matrix[i,j] for i,j in P8])
        sel=ids==ix;ind=masks[sel]
        assert np.array_equal(types[ind],projs[sel]) and np.array_equal(pair[ind],events[sel])
        assert keys(6*types+pair,[1]*256)==keys(6*projs[sel]+events[sel],mult[sel])
        for p,q,n,zero,prices,receipt,mz,mp in laws.values():
            mz.append(int(zero[types].sum(axis=1).min()))
            mp.append(int(prices[types].sum(axis=1).min()))
    result={}
    for name,(p,q,n,zero,prices,receipt,mz,mp) in laws.items():
        support=F(sum(p0*int(v) for p0,v in zip(p,zero))-sum(a*b for a,b in zip(q,mz)),n)
        price=F(sum(a*int(b) for a,b in zip(p,prices))-sum(a*b for a,b in zip(q,mp)),n*receipt["scale"])
        assert support==F(load(h/("support_"+name+".json"))["support"])<0
        assert mp==receipt["min28"] and price==F(receipt["score"])<0
        result[name]=dict(support=str(support),optimized=str(price),TV_lower_fixed_eight=str(-support))
    physical={}
    for name,n,edge,weights in [("C5",5,lambda i,j:(i-j)%5 in (1,4),[1,2,3,4,5]),("C7",7,lambda i,j:(i-j)%7 in (1,6),[5,3,2,3,2,1,1]),("empty",4,lambda i,j:False,[1,0,2,1]),("K2",2,lambda i,j:i!=j,[6,1])]:
        matrix=np.array([[int(edge(i,j)) for j in range(n)] for i in range(n)])
        red=np.array([int(i%2==0) for i in range(n)]);vec=np.array(weights)
        def sample(m):
            sets=np.array(list(combinations_with_replacement(range(n),m)))
            coeff=[math.factorial(m)//math.prod(math.factorial(k) for k in Counter(row).values())*math.prod(int(vec[i]) for i in row) for row in sets]
            return sets,np.array(coeff,dtype=np.int64)
        def event(s):
            return lut[sum(matrix[s[:,i],s[:,j]]<<k for k,(i,j) in enumerate(P6))+sum(red[s[:,i]]<<(15+i) for i in range(6))]
        six,ws=sample(6);assert min(event(six))>=0
        cnt=np.zeros(1031,dtype=np.int64);np.add.at(cnt,event(six),ws)
        two,w2=sample(2);u,v=two.T
        categories=2*(red[u]+red[v])+matrix[u,v]
        pairs=np.zeros(6,dtype=np.int64);np.add.at(pairs,categories,w2)
        eight,w8=sample(8);t=np.zeros((1031,6),dtype=np.int64)
        for omit,(i,j) in enumerate(P8):
            free=2*(red[eight[:,i]]+red[eight[:,j]])+matrix[eight[:,i],eight[:,j]]
            np.add.at(t,(event(eight[:,keep[omit]]),free),w8)
        delta=t-28*cnt[:,None]*pairs
        assert np.all(delta==0) and sum(cnt)==sum(weights)**6 and sum(w8)==sum(weights)**8
        physical[name]=dict(weights=weights,ordered_assignments=n**8,independent_identities=1031*6,max_residual=0)
    out=dict(checked_labelled=410*256,checked_missing_pairs=410*256*28,classes=len(ids),law_scores=result,physical=physical,sha256_table=digest(h/"colored8.npz"))
    (h/"independent.json").write_text(json.dumps(out,indent=2),encoding="utf-8")
    print(out)
if __name__=="__main__":verify()

