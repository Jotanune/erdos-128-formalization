"""Audit one signature square by unordered root sets and explicit ordered three-site extensions."""
import os
for opt in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","MKL_NUM_THREADS"):os.environ[opt]="3"
from signature_square import cm,read,ROOT,put,row,CAP,F
import sys
sys.path.insert(0,str(cm.H/"c2_physical"/"next"))
from audit_rows import lookup,signature,gen_tf_graphs_up_to
from itertools import combinations,permutations,product
from collections import Counter
import math
def check(name):
    rec=read(ROOT/(name+"_primal_signature.json"));key=rec["rows"][0]["label"];_,h,ind,vec=key.split("_")
    h=int(h);ind=tuple(map(int,ind.split(".")));v=tuple(map(int,vec.split(".")))
    G=gen_tf_graphs_up_to(8);T=G[5][1][h];masks=[s for s in range(32) if all(not(T[i][j] and s&(1<<i) and s&(1<<j)) for i,j in combinations(range(5),2))]
    tab={z:(int(i in ind),v[i]) for i,z in enumerate(masks)};lut=lookup(G,5,[h]);out=[]
    for A in G[8][1]:
        count=0
        for roots in combinations(range(8),5):
            r=lut.get(signature(A,roots),[]);tail=tuple(x for x in range(8) if x not in roots)
            for _,perm in r:
                rr=[roots[i] for i in perm];s=[tab[sum(A[j][i]<<k for k,i in enumerate(rr))] for j in tail]
                count+=sum((CAP.numerator-CAP.denominator*s[i][0])*s[j][1]*s[k][1] for i,j,k in permutations(range(3)))
        out.append(F(count,CAP.denominator*40320))
    nm,a,d=row(h,ind,v);assert key==nm and all(z==F(int(p),d) for z,p in zip(out,a))
    put(ROOT/(name+"_signature_check.json"),dict(key=key,type_coefficients=410,differences=0,constant=CAP))
    print(name,410,flush=True)
if __name__=="__main__":
    for name in sys.argv[1:]:check(name)
