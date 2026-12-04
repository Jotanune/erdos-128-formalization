"""Independent coefficient audit for the density times rooted-flag square lift."""
import os
for thread_var in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","MKL_NUM_THREADS"):
    os.environ[thread_var]="3"
import json,sys,math,hashlib
from pathlib import Path
from fractions import Fraction as F
from collections import Counter
from itertools import combinations, permutations, product, combinations_with_replacement
from functools import lru_cache
import numpy as np
P=Path(__file__).resolve().parent
sys.path.insert(0,str(P.parent/"sources"/"second"/"verify"))
import verify_zero_float as names
def mask(g,vs):
    return sum(1<<j for j,(a,b) in enumerate(combinations(vs,2)) if g[a][b])
def induced(g,vs):
    return [[g[a][b] for b in vs] for a in vs]
def orbit(reps,t):
    result={}
    for i,g in enumerate(reps):
        n=len(g);root=tuple(range(t))
        for tail in permutations(range(t,n)):
            k=mask(g,root+tail)
            assert result.setdefault(k,i)==i
    return result
def rooting_law(g,weights,typ,r,flag):
    t=len(typ);v=range(len(g));n=t+2*r;nf=1+max(flag.values());matrix=np.zeros((nf,nf),dtype=object)
    for roots in product(v,repeat=t):
        if mask(g,roots)!=mask(typ,range(t)):continue
        mu=math.prod(weights[j] for j in roots);counts=np.zeros(nf,dtype=object)
        for arm in product(v,repeat=r):counts[flag[mask(g,roots+arm)]]+=math.prod(weights[i] for i in arm)
        matrix+=mu*np.outer(counts,counts)
    return matrix
def multiset_law(g,w,n,lookup):
    ans=np.zeros(1+max(lookup.values()),dtype=object)
    for samples in combinations_with_replacement(range(len(w)),n):
        freq=Counter(samples);multiplicity=math.factorial(n)//math.prod(math.factorial(m) for m in freq.values())
        ans[lookup[mask(g,samples)]]+=multiplicity*math.prod(w[x] for x in samples)
    assert sum(ans)==sum(w)**n
    return ans
def main():
    types=names.gen_tf_graphs_up_to(8);orbits={n:orbit(types[n][1],0) for n in (4,6)};tot=0;cells=0
    data=np.load(P/"rooted_density_grams.npz")
    # Count both sides of each 8-host partition starting from its exterior positions.
    for n in (4,6):
        actual=np.zeros_like(data[f"A{n}"]);outer=8-n
        for idx,g in enumerate(types[8][1]):
            for ext in combinations(range(8),outer):
                inner=tuple(j for j in range(8) if j not in ext);i=orbits[n][mask(g,inner)]
                if n==6:
                    actual[idx,i]+=(1,g[ext[0]][ext[1]])
                else:
                    # Directed pair and disjoint directed pair taken from all 24 orderings.
                    count2=sum(g[a][b] for a,b in permutations(ext,2))
                    count4=sum(g[a][b]*g[c][d] for a,b,c,d in permutations(ext))
                    assert count2%2==count4%4==0
                    actual[idx,i]+=(6,count2//2,count4//4)
        assert np.array_equal(data[f"A{n}"],actual)
    # First count root embeddings, then choose an unordered first arm. The second arm is forced.
    checks=[];physical=0
    for target,aw in [(5,[1,1,1,1,1]),(5,[1,2,3,4,5]),(7,[1,2,1,3,2,2,1])]:
        g=[[int((a-b)%target in (1,target-1)) for a in range(target)] for b in range(target)]
        for n in (4,6):
            probs=multiset_law(g,aw,n,orbits[n]);checks.append((n,g,aw,probs))
    for n in (4,6):
        for t in range(0,n,2):
            r=(n-t)//2
            for key,typ in enumerate(types[t][1] if t else [[]]):
                reps=names.gen_tf_flags(t+r,t,typ)[1];flag=orbit(reps,t);M=np.zeros_like(data[f"m{n}_{t}_{key}"])
                for idx,g in enumerate(types[n][1]):
                    for roots in permutations(range(n),t):
                        if mask(g,roots)!=mask(typ,range(t)):continue
                        rest=tuple(a for a in range(n) if a not in roots)
                        for left in combinations(rest,r):
                            right=tuple(a for a in rest if a not in left)
                            M[idx,flag[mask(g,roots+left)],flag[mask(g,roots+right)]]+=math.factorial(r)**2
                assert np.array_equal(M,data[f"m{n}_{t}_{key}"]);tot+=1;cells+=M.size
                for nn,g,w,pr in checks:
                    if nn!=n:continue
                    direct=rooting_law(g,w,typ,r,flag);mixed=np.tensordot(pr,M,axes=1)
                    assert np.array_equal(direct*math.factorial(n),mixed)
                    physical+=direct.size
    receipt=dict(graphs_order8=410,rooted_kernels=tot,integer_gram_entries=cells,
        physical_rooted_moments=physical,physical_examples=["C5 uniform","C5 weights 1,2,3,4,5","C7 weights 1,2,1,3,2,2,1"],
        disjoint_density_entries=sum(data[z].size for z in ("A4","A6")),all_differences_zero=True,
        table_sha256=hashlib.sha256((P/"rooted_density_grams.npz").read_bytes()).hexdigest())
    (P/"local_gram_independent.json").write_text(json.dumps(receipt,indent=2),"utf8");print(receipt)
if __name__=="__main__":main()
