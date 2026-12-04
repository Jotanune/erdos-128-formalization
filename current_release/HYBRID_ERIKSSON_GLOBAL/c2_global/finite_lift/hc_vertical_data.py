"""Generate immutable Lean literals for the independent 410-host slice audit."""
import os,json
for k in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","MKL_NUM_THREADS"): os.environ[k]="1"
from pathlib import Path
from hc_vertical import eqmask
P=Path(__file__).resolve().parent
def arr(xs):return "#["+",".join(map(str,xs))+"]"
def main():
 d=json.loads((P/"hc243_vertical.json").read_bytes());M=d["original_edge_lanes"];G=d["outer_planes"];cost=d["physical_counter_lanes"];mods=[]
 hdr="namespace HybridFiniteLift.HC.Vertical\nset_option maxRecDepth 200000\n"
 lines=["import HCVerticalGeometry",hdr,"def inputEdges : Array (Array Nat) := "+arr(arr(row) for row in M),"def original (i j : Positions) := (inputEdges.getD i.val #[]).getD j.val 0","end HybridFiniteLift.HC.Vertical"]
 (P/"HCPlaneInputs.lean").write_text("\n".join(lines)+"\n",encoding="utf-8")
 for k,(cp,pp,lp,rp) in enumerate(G):
  vals=cp+[v for s in pp for v in s]+lp+rp
  cached=[eqmask(cp,j) for j in range(38)]+[eqmask(pp[i],v) for i in range(6) for v in range(8)]
  nm=f"HCPlaneData{k}";mods.append(nm)
  (P/(nm+".lean")).write_text("import HCPlaneInputs\n"+hdr+f"def outerSlice{k} : Array Nat := "+arr(vals)+"\n"+f"def outerCache{k} : Array Nat := "+arr(cached)+"\nend HybridFiniteLift.HC.Vertical\n",encoding="utf-8")
 (P/"hc_plane_modules.json").write_text(json.dumps(mods),encoding="utf-8")
if __name__=="__main__":main()

