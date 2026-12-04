"""Physical two-site products for every rooted six-type and marked pair orbit."""
import os
for key in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","MKL_NUM_THREADS"): os.environ[key]="1"
from pathlib import Path
from fractions import Fraction as F
import numpy as np
import itertools,json,sys,math,hashlib,time
DIR=Path(__file__).resolve().parent
EXT=DIR.parent/"sources"/"second"
sys.path.insert(0,str(EXT/"verify"))
from verify_zero_float import gen_tf_graphs_up_to
DEFAULT_LO=F(489,5000)
DEFAULT_HI=F(919,2500)
TABLE=DIR/"degree_pair_primitives.npz"
PAIRS=list(itertools.combinations(range(6),2))

def orbit_maps(graphs):
    p=np.asarray(list(itertools.permutations(range(6))),dtype=int)
    lookup={};orbits=[]
    for h,adj in enumerate(graphs):
        A=np.array(adj,dtype=int)
        codes=sum(A[p[:,i],p[:,j]]<<k for k,(i,j) in enumerate(PAIRS))
        for index in np.unique(codes,return_index=True)[1]:
            lookup[int(codes[index])]=(h,np.argsort(p[index]))
        aut=p[codes==codes[0]]
        left=set(itertools.product(range(6),repeat=2))
        while left:
            i,j=min(left)
            orb=sorted(set(zip(aut[:,i].tolist(),aut[:,j].tolist())))
            left.difference_update(orb)
            orbits.append((h,i,j,orb))
    return lookup,orbits

def build():
    graphs=gen_tf_graphs_up_to(8)
    lut,orbits=orbit_maps(graphs[6][1]);k=len(graphs[6][1]);n=len(graphs[8][1])
    totals=np.zeros((k,n),dtype=np.int16)
    d=np.zeros((k,n,6),dtype=np.int16);dd=np.zeros((k,n,6,6),dtype=np.int16)
    for col,adj in enumerate(graphs[8][1]):
        A=np.array(adj,dtype=np.int16)
        for t,u in itertools.combinations(range(8),2):
            roots=np.array([v for v in range(8) if v!=t and v!=u])
            mask=sum(int(A[roots[a],roots[b]])<<l for l,(a,b) in enumerate(PAIRS))
            h,lab=lut[mask];ro=roots[lab]
            p,q=A[t,ro],A[u,ro]
            totals[h,col]+=2;d[h,col,:]+=p+q
            dd[h,col,:,:]+=np.outer(p,q)+np.outer(q,p)
    rows=[];names=[];den=[]
    for h,i,j,orb in orbits:
        root=np.array([a for a,b in orb]);other=np.array([b for a,b in orb]);size=len(orb)
        m1=d[h][:,root].sum(axis=1);m2=d[h][:,other].sum(axis=1)
        m12=dd[h][:,root,other].sum(axis=1)
        rows.append(np.stack([totals[h]*size,m1,m2,m12]));names.append([h,i,j,size]);den.append(56*size)
    np.savez_compressed(TABLE,counts=np.array(rows,dtype=np.int16),keys=np.array(names,dtype=np.int16),
                        denominators=np.array(den,dtype=np.int16),masks=np.array(graphs[8][0],dtype=np.int64))
    return len(rows)

def degree_pair_rows(lo=DEFAULT_LO,hi=DEFAULT_HI):
    """Emit (name, integer numerator[410], positive denominator), valid if l<=D<=h.
    host ordering is the one in Eriksson b4e09. Both free sites are iid given six roots.
    On different orbits LL, LH, HH suffice since LH on the reversed pair supplies HL.
    """
    assert 0<=lo<=hi<=1
    with np.load(TABLE) as data:
        raw=data["counts"].astype(np.int64);keys=data["keys"];den=data["denominators"]
    for row,(h,i,j,_),d in zip(raw,keys,den):
        h,i,j,d=map(int,(h,i,j,d))
        for tags,a,b,sign in (("LL",lo,lo,1),("LU",lo,hi,-1),("UU",hi,hi,1)):
            coeff=[sign*a*b,-sign*b,-sign*a,F(sign)]
            scale=math.lcm(*(F(z).denominator for z in coeff))
            v=np.array([int(z*scale) for z in coeff],dtype=np.int64)@row
            yield f"degreePair_{tags}_{h}_{i}_{j}",v,scale*d

def scan():
    dual=json.loads((EXT/"certificates"/"d_star_n8_tight.json").read_bytes(),parse_float=F)["d_star_410"]
    norm=math.lcm(*(v.denominator for v in dual));w=np.array([int(z*norm) for z in dual],dtype=object)
    ws=sum(w);q=[];other={}
    distributions={}
    for folder in (DIR.parent/"global",DIR.parent/"regional"):
        for path in folder.glob("*.npz"):
            with np.load(path) as arrays:
                if "primal" in arrays and arrays["primal"].shape==(410,):
                    distributions[folder.name+"/"+path.stem]=arrays["primal"]
    for label,v,d in degree_pair_rows():
        s=F(int(v.astype(object)@w),d*ws);q.append((s,label))
        for nam,z in distributions.items():
            val=float(v@z)/d
            stats=other.setdefault(nam,dict(violated=0,min_value=1.,worst=None))
            if val<-1e-10:stats["violated"]+=1
            if val<stats["min_value"]:stats["min_value"]=val;stats["worst"]=label
    q.sort()
    report=dict(count=len(q),negative_exact=sum(s<0 for s,n in q),
        worst_exact=[dict(name=n,lhs=str(s)) for s,n in q[:12]],
        floating_primals=other,sha256=hashlib.sha256(TABLE.read_bytes()).hexdigest())
    (DIR/"degree_pair_scan.json").write_text(json.dumps(report,indent=2),encoding="utf-8")
    print("scan",len(q),report["negative_exact"],float(q[0][0]),q[0][1],other)
if __name__=="__main__":
    start=time.monotonic();print("orbit count",build());scan();print("seconds",time.monotonic()-start)


