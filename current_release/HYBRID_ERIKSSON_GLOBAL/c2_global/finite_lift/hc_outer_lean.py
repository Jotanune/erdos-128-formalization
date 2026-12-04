from pathlib import Path
import os,json
for k in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","MKL_NUM_THREADS"): os.environ[k]="1"
P=Path(__file__).resolve().parent
def arr(xs):return "#["+",".join(map(str,xs))+"]"
def main():
 d=json.loads((P/"hc_outer_data.json").read_bytes());mods=[]
 for j in range(0,410,50):
  nm=f"HCOuterData{j}";mods.append(nm);rows=[f"def outer{h} : Array Nat := "+arr(d["outer"][h]) for h in range(j,min(j+50,410))]
  (P/(nm+".lean")).write_text("import HCBoard\nnamespace HybridFiniteLift.HC\n"+"\n".join(rows)+"\nend HybridFiniteLift.HC\n",encoding="utf-8")
 (P/"HCOuterData.lean").write_text("\n".join("import "+m for m in mods)+"\nnamespace HybridFiniteLift.HC\ndef outerRows : Array (Array Nat) := "+arr(f"outer{i}" for i in range(410))+"\nend HybridFiniteLift.HC\n",encoding="utf-8")
 (P/"hc_outer_modules.json").write_text(json.dumps(mods+["HCOuterData"]),encoding="utf-8")
if __name__=="__main__":main()

