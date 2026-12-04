from pathlib import Path
import os,json,itertools
for k in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","MKL_NUM_THREADS"): os.environ[k]="1"
P=Path(__file__).resolve().parent
def arr(xs):return "#["+",".join(map(str,xs))+"]"
def main():
 d=json.loads((P/"hc_six_data.json").read_bytes());src=[r[0] for r in d["images"]]
 tab=[];lines=["import HCBitLogic","namespace HybridFiniteLift.HC","set_option maxRecDepth 200000"]
 for k,z in enumerate(d["images"]):
  e=[sum(1<<j for j,v in enumerate(z) if v>>t&1) for t in range(15)];tab.append(e);lines.append(f"def edges{k} : Array Nat := "+arr(e))
 lines+=["def receiverEdges : Array (Array Nat) := "+arr(f"edges{k}" for k in range(38)),"end HybridFiniteLift.HC"]
 (P/"HCReceiverData.lean").write_text("\n".join(lines)+"\n",encoding="utf-8")
if __name__=="__main__":main()

