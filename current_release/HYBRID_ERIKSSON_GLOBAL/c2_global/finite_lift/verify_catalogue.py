"""Pure-Python induction replay; inputs are code lists and extension witnesses only."""
import os
for k in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","MKL_NUM_THREADS"):os.environ[k]="1"
from pathlib import Path
import itertools,hashlib,json,time
HERE=Path(__file__).resolve().parent
def matrix(c,n):
    A=[[0]*n for _ in range(n)]
    for k,(i,j) in enumerate(itertools.combinations(range(n),2)):A[i][j]=A[j][i]=(c>>k)&1
    assert 0<=c<1<<(n*(n-1)//2)
    return A
def main():
    start=time.monotonic();path=HERE/"catalogue_witnesses.json";r=json.loads(path.read_bytes());candidates=r["codes"];trans=r["transitions"]
    assert candidates[0]==[0] and len(candidates)==9 and len(trans)==8 and len(candidates[8])==410;ns=[]
    for level,rows in enumerate(trans):
        small=[matrix(c,level) for c in candidates[level]];large=[matrix(c,level+1) for c in candidates[level+1]]
        needed=set()
        for i,A in enumerate(small):
            for mask in range(1<<level):
                selected=[a for a in range(level) if mask>>a&1]
                if not any(A[a][b] for a,b in itertools.combinations(selected,2)):needed.add((i,mask))
        seen=set();reached=set()
        for i,mask,h,pi in rows:
            assert (i,mask) in needed and (i,mask) not in seen;seen.add((i,mask));reached.add(h)
            assert sorted(pi)==list(range(level+1))
            for a,b in itertools.combinations(range(level+1),2):
                req=(mask>>a)&1 if b==level else small[i][a][b]
                assert large[h][pi[a]][pi[b]]==req
        assert seen==needed and reached==set(range(len(large)));ns.append(len(seen))
    sha=lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
    o={"dimensions":list(map(len,candidates)),"transitions":ns,"count":sum(ns),"replay":sha(Path(__file__)),"witnesses":sha(path),"seconds":time.monotonic()-start}
    (HERE/"catalogue_receipt.json").write_text(json.dumps(o,indent=2),encoding="utf-8");print(o)
if __name__=="__main__":main()

