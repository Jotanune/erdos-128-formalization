"""Generate per-slot certificate modules. Their numeric witnesses are rechecked by Lean."""
import os
for key in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","MKL_NUM_THREADS"): os.environ[key]="1"
import json,sys,time,hashlib
from pathlib import Path
from hc_vertical import ALL,eqmask,sw
P=Path(__file__).resolve().parent
def get(name):return json.loads((P/name).read_bytes())
def code(xs):return "["+",".join(map(str,xs))+"]"
def bitcost(tree,ps):
 if isinstance(tree,bool):return ALL if tree else 0
 i,lo,hi=tree;m=ps[i];return ((ALL^m)&bitcost(lo,ps))|(m&bitcost(hi,ps))
def incr(acc,carry):
 for i,old in enumerate(acc):
  if not carry:return
  acc[i]=old^carry;carry&=old
 if carry:acc.append(carry)
def decode(xs,h):return sum(((x>>h)&1)<<i for i,x in enumerate(xs))
def main():
 tick=time.monotonic();book=get("hc_outer_data.json");six=get("hc_six_data.json");ver=get("hc243_vertical.json");trees=get("hc_decisions.json");rec=get("hc243_permutation_counts.json")
 maps=[[six["ranks"][r] for r in book["aut"][q]] for q in six["active"]]
 out=["import HCDecisionData","import HCVerifiedBuy","namespace HybridFiniteLift.HC.Vertical","set_option maxHeartbeats 0","set_option maxRecDepth 200000"]
 for q,orders in enumerate(maps):
  out.append(f"def program{q} : Program := ⟨hc{q},by simp [actual],tree{q},treeGood{q},{code(orders)},by decide⟩")
 (P/"HCPrograms.lean").write_text("\n".join(out+["end HybridFiniteLift.HC.Vertical"])+"\n",encoding="utf-8")
 sums=[[[0]*410 for _ in range(3)] for q in maps];data=[]
 for t,(cp,pp,lp,rp) in enumerate(ver["outer_planes"]):
  a,b=divmod(t,7);y=sw(a,b+1);edge=ver["original_edge_lanes"][a][y];slot=[]
  for q,(k,orders) in enumerate(zip(six["active"],maps)):
   active=eqmask(cp,k);ones=[];cnt=[[],[],[]]
   for w in orders:
    p=[(w>>(3*i))&7 for i in range(6)];agree=active&(ALL^(bitcost(trees[q],[lp[j] for j in p])^bitcost(trees[q],[rp[j] for j in p])));ones.append(agree)
    for xs,z in zip(cnt,[active,agree,edge&agree]):incr(xs,z)
   for i,xs in enumerate(cnt):
    for h in range(410):sums[q][i][h]+=decode(xs,h)
   slot.append([active,ones,cnt])
  data.append(slot)
 for q,rows in enumerate(rec["primitives"]):
  for h,tri in enumerate(rows):
   m,a,c=(sums[q][j][h] for j in range(3));assert [m,c,2*a-m]==tri
 f=P/"hc_local_slices.json";f.write_text(json.dumps(data,separators=(",",":")),encoding="utf-8")
 print("matched",410*14,"in",time.monotonic()-tick,"SHA",hashlib.sha256(f.read_bytes()).hexdigest())
 for t,slot in enumerate(data):
  a,b=divmod(t,7)
  for s in range(0,14,7):
   body=[f"import HCProjection{t}","import HCPrograms","namespace HybridFiniteLift.HC.Vertical","set_option maxHeartbeats 0","set_option maxRecDepth 200000","set_option exponentiation.threshold 2048"]
   for q in range(s,min(14,s+7)):
    active,ones,cnt=slot[q];dataName=f"t{t}q{q}data";arg=f"program{q} (decodeGeometry dataset{t}) (original {a} (otherSlot {a} {b}))"
    body.append(f"def {dataName} : Counts := ⟨{','.join(code(x) for x in cnt)}⟩")
    body.append(f"def paid{t}q{q} : Paid {arg} := certify {arg} {active} {code(ones)} {dataName} (by decide) (by decide) (by decide)")
   (P/f"HCPrices{t}At{s}.lean").write_text("\n".join(body+["end HybridFiniteLift.HC.Vertical"])+"\n",encoding="utf-8")
if __name__=="__main__":main()

