"""Recount the fractional row from adjacency matrices by root-subset decomposition and explicit tail orders."""
import os
for key in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","MKL_NUM_THREADS"):os.environ[key]="1"
import itertools,sys,time,json,math,hashlib
from fractions import Fraction as F
from pathlib import Path
from collections import defaultdict
D=Path(__file__).resolve().parent;H=D.parents[2]
sys.path.insert(0,str(H/"sources"/"second"/"verify"))
from verify_zero_float import gen_tf_graphs_up_to
M=H/"c2_marked"
def key(G,p):return sum(G[i][j]<<k for k,(i,j) in enumerate(itertools.combinations(p,2)))
def rootmaps(Hg):
    t=len(Hg);lookup=defaultdict(list)
    for p in itertools.permutations(range(t)):lookup[key(Hg,p)].append(tuple(p.index(k) for k in range(t)))
    return lookup
def masklist(Hg):return [m for m in range(1<<len(Hg)) if all(not(Hg[i][j] and m>>i&1 and m>>j&1) for i,j in itertools.combinations(range(len(Hg)),2))]
def coeff_bal(b,ell,a,k,L,U):
    c=(U-4*b)/(2*ell)-k*U;assert 4*b<=L<U and min(c+k*L,c+k*U)>0
    f=lambda p:(p-4*b)**2/(4*(c+k*p))
    m=(f(U)-f(L))/(U-L)
    return list(map(F,(f(L)-L*m-2*b,m,1,c-2*b,a,-a,k)))
def row(G,Hg,vs,scale,co):
    t=len(Hg);assert t==5 and len(vs)==len(masklist(Hg))
    sg=dict(zip(masklist(Hg),vs));rm=rootmaps(Hg);res=[0]*7
    for root in itertools.combinations(range(8),t):
        prs=rm.get(key(G,root),[])
        if not prs:continue
        B=tuple(x for x in range(8) if x not in root)
        for perm in prs:
            R=tuple(root[i] for i in perm); signs={x:sg[sum(G[x][v]<<i for i,v in enumerate(R))] for x in B}
            for i,j,k in itertools.permutations(B):
                ed=G[i][j];x,y,z=signs[i],signs[j],signs[k];d=scale
                raw=(4*d*d,2*d*d*ed,ed*(d*d+x*y),4*x*y,2*d*ed*x,2*d*ed*z,2*ed*x*z)
                for k,v in enumerate(raw):res[k]+=v
    return sum(u*v for u,v in zip(res,co))/(4*math.factorial(8)*scale**2)
def first():
    data=json.loads((M/"quota_c3w240.json").read_bytes());r=data["rows"][0]
    return data,r
def main():
    start=time.monotonic();z,r=first();G=gen_tf_graphs_up_to(8);t,h=r["t"],r["h"];ref=G[t][1][h]
    b=F(z["b"]);l,u=F(z["l"])/2,F(z["u"])/2
    co=coeff_bal(b,F(r["ell"]),r["a"],r["k"],l,u)
    v=[row(a,ref,r["v"],r["den"],co) for a in G[8][1]]
    binary=json.loads((M/"quota_binary_c3w240.json").read_bytes())
    w=[F(int(x),int(binary["den"])) for x in binary["normalized_rational_weights"]]
    assert sum(w)==1 and min(w)>=0 and len(v)==len(w)==410
    price=sum(x*y for x,y in zip(w,v))
    assert price==F(r["score"])==F(binary["best_fractional"])<0
    out=dict(roots=t,root_type=h,role="Independent adjacency recount with all six ordered choices of three tail sites",denominator=r["den"],fractional_signature=r["v"],matrix_fractions=list(map(str,v)),nonzero=sum(x!=0 for x in v),score=str(price),compared_to_archive=True,binary_minimum=binary["binary_minimum"],primal_sha256=binary["sha256"],seconds=time.monotonic()-start)
    (D/"fractional_410.json").write_text(json.dumps(out,indent=2),encoding="utf-8")
    print(price,sum(x!=0 for x in v),out["seconds"])
if __name__=="__main__":main()

