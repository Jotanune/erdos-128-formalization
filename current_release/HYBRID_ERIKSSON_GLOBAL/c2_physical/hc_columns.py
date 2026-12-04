"""Direct reconstruction of the physical half-cut families in fullH (raw ordered counts)."""
import os
for v in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","MKL_NUM_THREADS"):os.environ[v]="1"
import itertools,math,pickle,gzip,json,sys,time,hashlib
from pathlib import Path
from fractions import Fraction as F
import numpy as np
D=Path(__file__).resolve().parent
S=D.parent/"c2_global";EXT=D.parent/"sources"/"second"
sys.path.insert(0,str(EXT/"verify"))
from verify_zero_float import gen_tf_graphs_up_to
B=F(489,20000);HI=F(3197,10000)
def key(g,p):
    return sum(int(g[p[i]][p[j]])<<b for b,(i,j) in enumerate(itertools.combinations(range(6),2)))
def main():
    start=time.monotonic();z=json.loads((S/"fullH_dual.json").read_bytes());active={row["family"]:row for row in z if row["family"].startswith("HC_")}
    types=gen_tf_graphs_up_to(8);rules={}
    for name,row in active.items():
        _,h,ell,s=name.split("_");h=int(h);ell=F(ell)
        masks=[m for m in range(64) if all(not(types[6][1][h][i][j] and m>>i&1 and m>>j&1) for i,j in itertools.combinations(range(6),2))]
        assert len(s)==len(masks) and set(s)<=set("+-") and ell>0 and F(row["weight"])>=0
        rules.setdefault(h,[]).append((name,ell,{m:1 if c=="+" else -1 for m,c in zip(masks,s)}))
    lut={}
    for h in rules:
        g=types[6][1][h]
        for perm in itertools.permutations(range(6)):
            cd=key(g,perm);q=tuple(perm.index(i) for i in range(6))
            lut.setdefault(cd,[]).append((h,q))
    cols={name:[] for name in active};primitive={name:[] for name in active}
    risk=HI/2-4*B;assert risk>=0
    for host in types[8][1]:
        counts={name:[0,0,0,0] for name in active}
        for v,w in itertools.combinations(range(8),2):
            subset=[t for t in range(8) if t!=v and t!=w]
            for h,q in lut.get(key(host,subset),()):
                roots=[subset[t] for t in q];ed=host[v][w]
                mv=sum(host[v][r]<<i for i,r in enumerate(roots));mw=sum(host[w][r]<<i for i,r in enumerate(roots))
                for name,ell,sigma in rules[h]:
                    sign=sigma[mv]*sigma[mw];u=counts[name]
                    # Two orders for the two unlabelled free sites.
                    u[0]+=2 if ed and sign==1 else 0
                    u[1]+=2
                    u[2]+=2*sign
        for h,rr in rules.items():
            for name,ell,sig in rr:
                mono,total,sign,_=counts[name]
                primitive[name].append((mono,total,sign))
                cols[name].append((F(mono,2)+(risk*ell/2-2*B)*total+(risk/(2*ell)-2*B)*sign)/40320)
    # Catalog is opened only after the independent counts have finished.
    with gzip.open(S/"fullH_catalog.pkl.gz","rb") as file:catalog=pickle.load(file)[2]
    for name,v in cols.items():
        given,d=catalog[name];assert int(active[name]["den"])==int(d)
        assert all(F(int(a),int(d))==b for a,b in zip(given,v)),name
    np.savez_compressed(D/"HC_integer_primitives.npz",names=np.array(list(primitive)),values=np.array(list(primitive.values()),dtype=np.int32))
    rec=dict(target=str(B),density_cap=str(HI),signed_root_types=sorted(rules),rules=len(cols),host_types=410,
             exact_coefficients=len(cols)*410,max_abs_difference=0,rule_sha256=hashlib.sha256((S/"fullH_dual.json").read_bytes()).hexdigest(),
             digests={k:hashlib.sha256((" ".join(map(str,v))).encode()).hexdigest() for k,v in cols.items()},seconds=time.monotonic()-start)
    (D/"HC_columns_receipt.json").write_text(json.dumps(rec,indent=2),encoding="utf-8")
    print(rec["rules"],rec["exact_coefficients"],rec["max_abs_difference"],rec["seconds"])
if __name__=="__main__":main()


