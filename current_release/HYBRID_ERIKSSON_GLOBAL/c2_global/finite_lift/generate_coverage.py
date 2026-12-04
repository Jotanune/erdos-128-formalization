from pathlib import Path
import os,json,itertools
for k in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","MKL_NUM_THREADS"):os.environ[k]="1"
P=Path(__file__).resolve().parent
def arr(xs):return "#["+",".join(map(str,xs))+"]"
def rowpacked(code,n):
    bits=0
    for b,(i,j) in enumerate(itertools.combinations(range(n),2)):
        if code>>b&1:bits|=1<<(n*i+j)|1<<(n*j+i)
    return bits
def emit():
    r=json.loads((P/"catalogue_witnesses.json").read_bytes());codes=r["codes"];trans=r["transitions"]
    h="import CatalogueCore\nnamespace HybridFiniteLift.Catalogue\nset_option maxRecDepth 100000\n"
    for n,cc in enumerate(codes):h+=f"def hosts{n} : Array Nat := {arr([rowpacked(c,n) for c in cc])}\n"
    for n,rows in enumerate(trans):
        out=[[0]*(2**n) for _ in codes[n]]
        for i,s,k,perm in rows:
            inverse=[perm.index(j) for j in range(n+1)]
            a=sum(z<<(3*j) for j,z in enumerate(perm));b=sum(z<<(3*j) for j,z in enumerate(inverse))
            out[i][s]=(b<<33)|(a<<9)|k
        for j,bk in enumerate(out):h+=f"def p{n}_{j} : Array Nat := {arr(bk)}\n"
        h+=f"def programs{n} : Array (Array Nat) := {arr([f'p{n}_{j}' for j in range(len(out))])}\n"
    (P/"CatalogueData.lean").write_text(h+"end HybridFiniteLift.Catalogue\n",encoding="utf-8")
    n=7
    z="import CatalogueData\nnamespace HybridFiniteLift.Catalogue\nset_option maxRecDepth 200000\nset_option maxHeartbeats 0\n"
    z+='theorem benchmark : bankOK 7 (hosts7.getD 0 0) hosts8 p7_0 := by decide\nend HybridFiniteLift.Catalogue\n'
    (P/"BenchCoverage.lean").write_text(z,encoding="utf-8")
if __name__=="__main__":emit()

