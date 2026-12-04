from pathlib import Path
import os,json,itertools
for k in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","MKL_NUM_THREADS"): os.environ[k]="1"
P=Path(__file__).resolve().parent
def tree(bits,order):
 if not bits:return False
 if len(bits)==(1<<len(order)):return True
 ix=order[0];rest=order[1:]
 a=tree([m for m in bits if not m>>ix&1],rest);b=tree([m for m in bits if m>>ix&1],rest)
 return a if a==b else (ix,a,b)
def cost(q):return 1 if isinstance(q,bool) else 1+cost(q[1])+cost(q[2])
def lean(q):
 if isinstance(q,bool):return ".yes" if q else ".no"
 return "(.branch "+str(q[0])+" "+lean(q[1])+" "+lean(q[2])+")"
def main():
 r=json.loads((P/"hc243_permutation_counts.json").read_bytes());d=json.loads((P/"hc_six_data.json").read_bytes());ed=list(itertools.combinations(range(6),2));trees=[];lines=["import HCDecisionTree","namespace HybridFiniteLift.HC.Vertical","set_option maxHeartbeats 0","set_option maxRecDepth 200000"]
 for k,name in enumerate(r["names"]):
  _,sid,ell,s=name.split("_");z=d["matrices"][int(sid)]
  masks=[m for m in range(64) if all(not(z>>(6*i+j)&1 and m>>i&1 and m>>j&1) for i,j in ed)]
  yes=[m for m,flag in zip(masks,s) if flag=="+"];best=min((tree(yes,perm) for perm in itertools.permutations(range(6))),key=cost);trees.append(best);lines.append(f"def tree{k} : Decision := "+lean(best));lines.append(f"theorem treeGood{k} : ∀ j : Fin 64, decisionBit tree{k} j.val = hc{k}.positiveMasks.testBit j.val := by decide")
 lines+=["end HybridFiniteLift.HC.Vertical"]
 (P/"HCDecisionData.lean").write_text("\n".join(lines)+"\n",encoding="utf-8")
 (P/"hc_decisions.json").write_text(json.dumps(trees),encoding="utf-8")
 print([cost(q) for q in trees])
if __name__=="__main__":main()

