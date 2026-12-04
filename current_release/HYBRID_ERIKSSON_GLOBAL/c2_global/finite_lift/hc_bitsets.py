"""Evaluate the nine marks on 720 ranks simultaneously and cross-check every active H6 permutation."""
from pathlib import Path
import os,json,itertools
for k in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","MKL_NUM_THREADS"): os.environ[k]="1"
P=Path(__file__).resolve().parent
def arr(xs):return "#["+",".join(map(str,xs))+"]"
def main():
 d=json.loads((P/"hc_six_data.json").read_bytes());per=[tuple((w>>(i*3))&7 for i in range(6)) for w in d["ranks"]];ed=list(itertools.combinations(range(6),2));masks=[[0]*15 for _ in ed]
 for r,p in enumerate(per):
  for i,(a,b) in enumerate(ed):masks[i][ed.index(tuple(sorted((p[a],p[b]))))]|=1<<r
 allbits=(1<<720)-1
 for m in masks:
  assert sum(m)==allbits and all(q.bit_count()==48 for q in m)
  assert all(a&b==0 for a,b in itertools.combinations(m,2))
 ids=sorted(set(d["active"]));co=[r[0] for r in d["images"]];res=[]
 for h,H in enumerate(d["images"]):
  induced=[sum(m[j] for j in range(15) if (co[h]>>j)&1) for m in masks]
  for k in ids:
   g=allbits
   for i,z in enumerate(induced):g&=z if co[k]>>i&1 else allbits^z
   check=sum(1<<r for r,w in enumerate(H) if w==co[k]);assert check==g
   assert not g or h==k
   res.append([h,k,g])
 lines=["import HCPacked","namespace HybridFiniteLift.HC","set_option maxRecDepth 200000","set_option maxHeartbeats 0"]
 for i,r in enumerate(masks):lines.append(f"def lane{i} : Array Nat := "+arr(r))
 lines+=["def pairLanes : Array (Array Nat) := "+arr(f"lane{i}" for i in range(15)),
  "def allRanks : Nat := 2^720-1","def coreWords : Array Nat := "+arr(co),
  "def symMasks : Array Nat := "+arr(sum(1<<r for r,w in enumerate(H) if w==co[h]) if h in ids else 0 for h,H in enumerate(d["images"])),
  "end HybridFiniteLift.HC"]
 (P/"HCPairBitData.lean").write_text("\n".join(lines)+"\n",encoding="utf-8")
 rec=dict(pair_lanes=225,occurrences=10800,actual_cores=38,distinct_marks=9,mask_equalities=len(res),nonempty=sum(m>0 for h,k,m in res),full_comparison_bits=len(res)*720,max_diff=0)
 (P/"hc_bitset_gate.json").write_text(json.dumps(rec,indent=2),encoding="utf-8");print(rec)
if __name__=="__main__":main()

