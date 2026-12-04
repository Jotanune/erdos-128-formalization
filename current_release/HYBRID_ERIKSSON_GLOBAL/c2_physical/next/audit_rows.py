"""Independent order-eight audit using five-/four-root subsets and factorial tail moments.

The only source import enumerates the unlabelled types in Eriksson's published order.
Neither the producer's permutation counts nor its coefficient conversion are invoked.
"""
import os
for key in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","MKL_NUM_THREADS"): os.environ[key]="1"
import itertools,math,gzip,pickle,json,hashlib,time,sys
from fractions import Fraction as Q
from pathlib import Path
from collections import defaultdict
D=Path(__file__).resolve().parent
EXT=D.parents[1]/"sources"/"second"
sys.path.insert(0,str(EXT/"verify"))
from verify_zero_float import gen_tf_graphs_up_to
OUT=D.parents[1]/"c2_global"/"ratchet"
fact=math.factorial
def signature(A,p):
    return sum(A[i][j]<<k for k,(i,j) in enumerate(itertools.combinations(p,2)))
def coefficient_settings(fam,b,lo,hi):
    f=fam.split("_")
    if f[0]=="ARMS":
        t,h=int(f[1]),int(f[2]);l=Q(f[3]);a,k=int(f[4]),int(f[5]);st=f[6]
        assert lo>=4*b and hi>=lo
        z=1/(2*l)-k
        c=[-2*b*(1+l),l/2,1,-2*b*(1+1/l),a,-a,k,z]
        if t==5:c[3]+=z*(hi if z>=0 else 4*b);c[7]=0
    else:
        assert f[0]=="BAL"
        t,h=5,int(f[1]);l=Q(f[2]);a,k=int(f[3]),int(f[4]);st=f[5]
        C=(hi-4*b)/(2*l)-k*hi
        assert lo<hi and C+k*lo>0 and C+k*hi>0
        def value(z):return (z-4*b)**2/(4*(C+k*z))
        slope=(value(hi)-value(lo))/(hi-lo)
        c=[value(lo)-slope*lo-2*b,slope,1,C-2*b,a,-a,k,0]
    assert l>0 and abs(a)<=1 and abs(a)+abs(1+k)<=2 and set(st)<={"+","-"}
    return t,h,st,list(map(Q,c))
def lookup(G,t,hs):
    d=defaultdict(list)
    for h in hs:
        A=G[t][1][h]
        for perm in itertools.permutations(range(t)):
            d[signature(A,perm)].append((h,tuple(perm.index(j) for j in range(t))))
    return d
def tail(signs,edges):
    m=len(signs); W=sum(signs); f=fact(m-2); g=fact(m-3)
    v=[4*fact(m),0,0,4*f*(W*W-m),0,0,0,0]
    for i,j in edges:
        x,y=signs[i],signs[j];rem=W-x-y
        v[1]+=4*f;v[2]+=2*f*(1+x*y);v[4]+=2*f*(x+y)
        v[5]+=4*g*rem;v[6]+=2*g*(x+y)*rem
        if m==4:v[7]+=4*(rem*rem-m+2)
    return v
def audit(tag,b,lo,hi):
    start=time.monotonic();file=OUT/(tag+"_dual.json")
    rows=[r for r in json.loads(file.read_bytes()) if r["family"].startswith(("ARMS_","BAL_"))]
    assert rows
    G=gen_tf_graphs_up_to(8);summaries={}; allrules={}
    ts=defaultdict(lambda:defaultdict(dict))
    for r in rows:
        n=r["family"];t,h,st,co=coefficient_settings(n,b,lo,hi)
        masks=[m for m in range(1<<t) if all(not(G[t][1][h][i][j] and m>>i&1 and m>>j&1) for i,j in itertools.combinations(range(t),2))]
        assert len(st)==len(masks)
        ts[t][h][st]={m:(1 if s=="+" else -1) for m,s in zip(masks,st)}
        assert r["kind"]=="L" and r["index"]==0 and list(map(Q,r["coeff"]))==[1] and Q(r["weight"])>0
        allrules[n]=(t,h,st,co,r["den"])
    lut={t:lookup(G,t,inv) for t,inv in ts.items()}
    with gzip.open(OUT/(tag+"_catalog.pkl.gz"),"rb") as f:actual=pickle.load(f)[2]
    allnums={s:[] for s in allrules}
    for ix,A in enumerate(G[8][1]):
        primitive=defaultdict(lambda:[0]*8)
        for t,inv in ts.items():
            for S in itertools.combinations(range(8),t):
                ents=lut[t].get(signature(A,S),[])
                if not ents:continue
                B=tuple(x for x in range(8) if x not in S)
                ed=tuple((i,j) for i,j in itertools.combinations(range(len(B)),2) if A[B[i]][B[j]])
                for h,per in ents:
                    rm=tuple(S[j] for j in per)
                    masks=[sum(A[v][r]<<i for i,r in enumerate(rm)) for v in B]
                    for st,z in inv[h].items():
                        p=tail([z[m] for m in masks],ed);arr=primitive[t,h,st]
                        for j,u in enumerate(p):arr[j]+=u
        for n,(t,h,st,co,den) in allrules.items():
            p=primitive[t,h,st]
            num=sum(x*y for x,y in zip(p,co))/(4*fact(8))
            vec,den0=actual[n]
            assert den==den0 and num==Q(int(vec[ix]),int(den0)),(ix,n,num,int(vec[ix]),den0)
            allnums[n].append(str(num))
    for n,v in allnums.items():
        summaries[n]={"columns":len(v),"fraction_sha256":hashlib.sha256("\n".join(v).encode()).hexdigest(),"nonzero":sum(z!="0" for z in v)}
    receipt=dict(file=file.name,dual_sha256=hashlib.sha256(file.read_bytes()).hexdigest(),threshold=str(b),P=[str(lo),str(hi)],rows=len(rows),columns=410,compared=len(rows)*410,max_abs_difference="0",method="Unordered root subsets, canonical root embeddings; free-site factorial moments summed over unordered tail edges.",rules=summaries,seconds=time.monotonic()-start)
    (D/(tag+"_independent_columns.json")).write_text(json.dumps(receipt,indent=2),encoding="utf-8")
    print(receipt["compared"],receipt["max_abs_difference"],receipt["seconds"])
if __name__=="__main__": audit(sys.argv[1],Q(sys.argv[2]),Q(sys.argv[3]),Q(sys.argv[4]))

