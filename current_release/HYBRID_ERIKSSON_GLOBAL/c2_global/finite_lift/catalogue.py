"""Independent finite catalogue coverage through adjoining one arbitrary vertex."""
import os
for v in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","MKL_NUM_THREADS"):os.environ[v]="1"
from pathlib import Path
import itertools,json,sys,time,hashlib
import numpy as np
HERE=Path(__file__).resolve().parent
SRC=HERE.parent.parent/"sources"/"second"/"verify";sys.path.insert(0,str(SRC))
from verify_zero_float import gen_tf_graphs_up_to

def code(M):
    return sum(int(M[i][j])<<k for k,(i,j) in enumerate(itertools.combinations(range(len(M)),2)))
def extension(A,mask):
    return [list(row)+[(mask>>i)&1] for i,row in enumerate(A)]+[[(mask>>i)&1 for i in range(len(A))]+[0]]
def masks0(A):
    return [s for s in range(1<<len(A)) if all(not A[i][j] or (s&(1<<i))==0 or (s&(1<<j))==0 for i,j in itertools.combinations(range(len(A)),2))]
def main():
    start=time.monotonic();g=gen_tf_graphs_up_to(8);graphs={n:g[n][1] for n in range(1,9)};graphs[0]=[[]];table=[]
    for n in range(8):
        candidates={(idx,s):code(extension(A,s)) for idx,A in enumerate(graphs[n]) for s in masks0(A)}
        keys=np.array(sorted(set(candidates.values())),dtype=np.int32);witnesses={};perm=np.array(list(itertools.permutations(range(n+1))),dtype=np.int16).T
        for h,A in enumerate(graphs[n+1]):
            mat=np.array(A,dtype=np.int32);allcodes=np.zeros(perm.shape[1],dtype=np.int32)
            for k,(i,j) in enumerate(itertools.combinations(range(n+1),2)):allcodes+=mat[perm[i],perm[j]]<<k
            a,first=np.unique(allcodes,return_index=True);overlap,pos,_=np.intersect1d(a,keys,return_indices=True)
            for c,pi in zip(overlap,first[pos]):
                assert int(c) not in witnesses
                witnesses[int(c)]=[h,perm[:,pi].tolist()]
        assert len(witnesses)==len(keys);table.append([[i,s,*witnesses[c]] for (i,s),c in candidates.items()])
    output={"codes":[[code(A) for A in graphs[n]] for n in range(9)],"transitions":table}
    p=HERE/"catalogue_witnesses.json";p.write_text(json.dumps(output,separators=(",",":")),encoding="utf-8")
    print([len(x) for x in table],time.monotonic()-start,hashlib.sha256(p.read_bytes()).hexdigest())
if __name__=="__main__":main()

