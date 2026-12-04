from pathlib import Path
import os,json
for k in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","MKL_NUM_THREADS"): os.environ[k]="1"
P=Path(__file__).resolve().parent
def arr(v):return "#["+",".join(map(str,v))+"]"
def main():
 d=json.loads((P/"hc_outer_data.json").read_bytes());n=240;data=d["outer"][n];wd=d["host8"][n]
 lines=["import HCBoard","import Coverage243","namespace HybridFiniteLift.HC","set_option maxHeartbeats 0","set_option maxRecDepth 200000",
 f"def beta240Board : Array Nat := {arr(data)}",f"def beta240Matrix : Nat := {wd}",
 f"theorem matrix240 : Catalogue.hosts8.getD 240 0 = beta240Matrix := by decide"]
 for a in range(8):
  lines.append(f"theorem board240_{a} : ∀ b : Fin 7, boardOK beta240Matrix (beta240Board.getD (7*{a}+b.val) 0) {a} b := by decide")
 lines+=["theorem physical240 (a : Positions) (b : Fin 7) : boardOK (Catalogue.hosts8.getD 240 0) (beta240Board.getD (7*a.val+b.val) 0) a b := by","  rw [matrix240]","  fin_cases a <;> first | exact board240_0 b | exact board240_1 b | exact board240_2 b | exact board240_3 b | exact board240_4 b | exact board240_5 b | exact board240_6 b | exact board240_7 b","end HybridFiniteLift.HC","#print axioms HybridFiniteLift.HC.physical240"]
 (P/"HCBoard240.lean").write_text("\n".join(lines)+"\n",encoding="utf-8")
if __name__=="__main__":main()

