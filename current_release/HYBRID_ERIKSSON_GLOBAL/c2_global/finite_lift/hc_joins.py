from pathlib import Path
import os,json,sys
for k in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","MKL_NUM_THREADS"): os.environ[k]="1"
P=Path(__file__).resolve().parent
def main():
 kind=sys.argv[1]
 if kind=="lane":
  state="hc_lane_state.json";fname="HCLaneAll";total=720;pred="laneCorrect i";mk=lambda a,n:f"HCLaneAt{a}N{n}";last="theorem allPairLanes (r : Fin 720) : laneCorrect r.val := by"
 else:
  state="hc_receiver_state.json";fname="HCReceiverAll";total=38;pred="checkedEdges i ∧ receive i = true";mk=lambda a,n:f"HCReceiversAt{a}N{n}";last="theorem allReceiverTables (r : Fin 38) : checkedEdges r.val ∧ receive r.val = true := by"
 d=json.loads((P/state).read_bytes());assert not d["todo"]
 done=sorted(d["done"]);assert sum(n for a,n in done)==total
 src=["import "+mk(a,n) for a,n in done]+["import CoverageGlue","namespace HybridFiniteLift.HC","set_option maxHeartbeats 0","set_option maxRecDepth 200000"]
 def go(segs):
  if len(segs)==1:return "ok"+mk(*segs[0])
  q=len(segs)//2;l=segs[:q];r=segs[q:];a=l[0][0];u=sum(n for _,n in l);v=sum(n for _,n in r);assert a+u==r[0][0]
  lm=go(l);rm=go(r);nm=f"merge{kind.title()}{a}_{u+v}"
  src.append(f"private theorem {nm} : ∀ j : Fin {u+v}, (fun i : Nat => {pred}) ({a}+j.val) := Catalogue.joinRange (P := fun i : Nat => {pred}) {a} {u} {v} {lm} {rm}")
  return nm
 g=go(done);src.extend([last,f"  simpa only [Nat.zero_add] using {g} r"])
 if kind!="lane":src+=["theorem allReceivers (k : Fin 38) (q : Recipe) (hq : q∈actual) : matchBook k.val q := received _ (allReceiverTables k).1 (allReceiverTables k).2 q hq"]
 theorem="allPairLanes" if kind=="lane" else "allReceivers"
 src+=["end HybridFiniteLift.HC","#print axioms HybridFiniteLift.HC."+theorem]
 (P/(fname+".lean")).write_text("\n".join(src)+"\n",encoding="utf-8")
if __name__=="__main__":main()

