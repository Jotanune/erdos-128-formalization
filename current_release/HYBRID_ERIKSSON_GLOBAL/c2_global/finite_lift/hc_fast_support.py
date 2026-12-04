from pathlib import Path
import os,json
for k in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","MKL_NUM_THREADS"): os.environ[k]="1"
P=Path(__file__).resolve().parent
def main():
 d=json.loads((P/"hc_six_data.json").read_bytes());seen=set(d["active"]);codes=[v[0] for v in d["images"]]
 lines=["import HCSixCore","namespace HybridFiniteLift.HC","set_option maxRecDepth 100000",
   "def owner (code : Nat) : Nat := "+''.join(f"if code={codes[h]} then {h} else " for h in sorted(seen))+"38"]
 words=[]
 for k,row in enumerate(d["images"]):
  if k not in seen:words.append("[]");continue
  aut=[i for i,v in enumerate(row) if v==codes[k]];words.append("["+",".join(map(str,aut))+"]")
 lines+=["def automorphismLists : Array (List (Fin 720)) := #["+ ",".join(words)+"]",
  "def own (i : Nat) : List (Fin 720) := automorphismLists.getD i []","end HybridFiniteLift.HC"]
 (P/"HCSupportData.lean").write_text("\n".join(lines)+"\n",encoding="utf-8")
if __name__=="__main__":main()

