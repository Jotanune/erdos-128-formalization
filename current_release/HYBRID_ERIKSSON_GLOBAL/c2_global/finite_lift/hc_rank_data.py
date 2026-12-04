from pathlib import Path
import os,json,math,sys,itertools,hashlib
for k in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","MKL_NUM_THREADS"): os.environ[k]="1"
P=Path(__file__).resolve().parent
sys.path.insert(0,str(P.parent.parent/"sources"/"second"/"verify"))
from verify_zero_float import gen_tf_graphs_up_to
def rankp(n,v):
 if n==0:return ()
 j,r=divmod(v,math.factorial(n-1));rest=rankp(n-1,r)
 return (j,)+tuple(0 if k+1==j else k+1 for k in rest)
def arr(xs):return "#["+",".join(map(str,xs))+"]"
def main():
 perms=[rankp(6,i) for i in range(720)];assert len(set(perms))==720
 raw=json.loads((P/"hc243_permutation_counts.json").read_bytes()); gs=gen_tf_graphs_up_to(8)[6][1];ed=list(itertools.combinations(range(6),2))
 core=lambda g,p:sum(g[p[i]][p[j]]<<l for l,(i,j) in enumerate(ed))
 sid=[int(k.split("_")[1]) for k in raw["names"]]; words=[sum(a<<(3*i) for i,a in enumerate(p)) for p in perms]
 table=[[core(g,p) for p in perms] for g in gs]
 canon=[sum(g[i][j]<<(i*6+j) for i in range(6) for j in range(6)) for g in gs]
 lines=["import HCPacked","namespace HybridFiniteLift.HC","set_option maxRecDepth 200000","set_option maxHeartbeats 0"]
 lines+=["def rankedWords : Array Nat := "+arr(words),"def coreMatrices : Array Nat := "+arr(canon)]
 for j,row in enumerate(table):lines.append(f"def coreImages{j} : Array Nat := "+arr(row))
 lines+=["def coreImages : Array (Array Nat) := "+arr(f"coreImages{i}" for i in range(38)),"end HybridFiniteLift.HC"]
 (P/"HCSixData.lean").write_text("\n".join(lines)+"\n",encoding="utf-8")
 info=dict(ranks=words,matrices=canon,images=table,shape=[38,720],active=sid);(P/"hc_six_data.json").write_text(json.dumps(info,separators=(",",":")),encoding="utf-8")
if __name__=="__main__":main()

