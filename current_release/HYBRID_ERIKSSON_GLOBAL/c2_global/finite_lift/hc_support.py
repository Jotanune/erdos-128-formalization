"""Store the sparse support of each distinct six-root pattern for a reproducible formal pricing certificate."""
import os
for k in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","MKL_NUM_THREADS"): os.environ[k]="1"
from pathlib import Path
from fractions import Fraction as F
import hashlib,json,itertools,sys,time
import numpy as np
P=Path(__file__).resolve().parent
sys.path.insert(0,str(P.parent.parent/"sources"/"second"/"verify"))
from verify_zero_float import gen_tf_graphs_up_to
def main():
 t=time.monotonic();gs=gen_tf_graphs_up_to(8);raw=json.loads((P/"hc243_permutation_counts.json").read_bytes());codes=[]
 pairs=list(itertools.combinations(range(6),2))
 for n in raw["names"]:
  g=gs[6][1][int(n.split("_")[1])]
  codes.append(sum(g[i][j]<<ix for ix,(i,j) in enumerate(pairs)))
 orders=np.array(list(itertools.permutations(range(8))),dtype=np.uint32);pts=orders.T
 cv=np.array([1<<(3*i) for i in range(8)],dtype=np.uint32);direct=orders@cv;inverse=np.argsort(orders,axis=1).astype(np.uint32)@cv
 support={c:[] for c in set(codes)}
 for host in gs[8][1]:
  a=np.asarray(host,np.uint16);root=sum(a[pts[i],pts[j]]<<ix for ix,(i,j) in enumerate(pairs))
  for code,rows in support.items():
   ix=np.where(root==code)[0];rows.append(list(map(list,zip(direct[ix].tolist(),inverse[ix].tolist()))))
 p=P/"hc_sparse_support.json";p.write_text(json.dumps(support,separators=(",",":")),encoding="utf-8")
 for k,c in enumerate(codes):
  assert [len(row) for row in support[c]] == [row[0] for row in raw["primitives"][k]]
 k,j=0,365;words=support[codes[k]][j]
 l=["import HCSparse","import Coverage243","namespace HybridFiniteLift.HC","set_option maxHeartbeats 0","set_option maxRecDepth 200000","open scoped BigOperators"]
 l+=["def witnesses365 : List (Equiv.Perm Positions) := ["+",".join(f"orderOf {a} {b} (by decide) (by decide)" for a,b in words)+"]"]
 l+=["theorem cover365 : traverse hc0 (Catalogue.representative 365) (known witnesses365) 8 (fun _ => 0) = true := by decide"]
 l+=["theorem total365 : rawTotal hc0 (Catalogue.representative 365) = 1039252 := by","  rw [sparse_total _ _ witnesses365 cover365]","  decide"]
 price=F(raw["prices"][k][j]);l+=["theorem price365 : orbit8 (host hc0 threshold cap) (Catalogue.representative 365) = "+f"{price.numerator}/{price.denominator} := by","  rw [exact_price hc0 _ (by simp [actual]),total365]","  norm_num [evalDen]","end HybridFiniteLift.HC","#print axioms HybridFiniteLift.HC.price365"]
 (P/"HCExample365.lean").write_text("\n".join(l),encoding="utf-8")
 out=dict(witnesses=sum(len(x) for a in support.values() for x in a),price_occurrences=sum(len(q) for c in codes for q in support[c]),permutations=40320,distinct_six_patterns=len(support),sha256=hashlib.sha256(p.read_bytes()).hexdigest(),seconds=time.monotonic()-t)
 print(out);(P/"hc_sparse_support_receipt.json").write_text(json.dumps(out,indent=2),encoding="utf-8")
if __name__=="__main__":main()

