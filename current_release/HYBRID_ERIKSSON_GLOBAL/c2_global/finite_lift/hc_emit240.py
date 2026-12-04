from pathlib import Path
import os,json
for k in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","MKL_NUM_THREADS"): os.environ[k]="1"
P=Path(__file__).resolve().parent
def main():
 t=json.loads((P/"hc243_factorized.json").read_bytes())["charged_numerators"][240];mods=[]
 for a in range(0,14,2):
  nm=f"HCCost240At{a}";mods.append(nm);s=["import HCBoard240","import HCLastMile","namespace HybridFiniteLift.HC","set_option maxRecDepth 200000","set_option maxHeartbeats 0"]
  for i in [a,a+1]:s.append(f"theorem cost240_{i} : boardSum hc{i} beta240Board = ({t[i]} : Int) := by decide")
  s.append("end HybridFiniteLift.HC");(P/(nm+".lean")).write_text("\n".join(s)+"\n",encoding="utf-8")
 (P/"hc_cost240_modules.json").write_text(json.dumps(mods),encoding="utf-8")
 s=["import "+m for m in mods]+["import HCLaneAll","import HCReceiverAll","namespace HybridFiniteLift.HC","set_option maxRecDepth 200000","set_option maxHeartbeats 0"]
 for i in range(14):
  s+= [f"theorem price240_{i} : orbit8 (host hc{i} threshold cap) (Catalogue.representative 240) = (({t[i]} : Int):ℝ)/(evalDen:ℝ) := by",
    f"  have hq : hc{i} ∈ actual := by simp [actual]",
    f"  exact (quote_board hc{i} hq 240 beta240Board physical240 allPairLanes (fun k => allReceivers k hc{i} hq)).trans","    (congrArg (fun z : Int => (z:ℝ)/(evalDen:ℝ)) cost240_"+str(i)+")"]
 s+=["end HybridFiniteLift.HC","#print axioms HybridFiniteLift.HC.price240_0","#print axioms HybridFiniteLift.HC.price240_13"]
 (P/"HCFinal240.lean").write_text("\n".join(s)+"\n",encoding="utf-8")
if __name__=="__main__":main()

