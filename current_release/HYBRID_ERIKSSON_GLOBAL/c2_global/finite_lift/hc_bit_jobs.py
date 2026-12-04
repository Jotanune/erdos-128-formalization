from pathlib import Path
import os,json,time,subprocess,sys
for k in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","MKL_NUM_THREADS"): os.environ[k]="1"
from coverage_jobs import run,completed
P=Path(__file__).resolve().parent
def name(a,n):return f"HCLaneAt{a}N{n}"
def write(a,n):
 m=name(a,n);s=f"import HCBitLogic\nnamespace HybridFiniteLift.HC\nset_option maxHeartbeats 0\nset_option maxRecDepth 200000\ntheorem ok{m} : ∀ j : Fin {n}, laneCorrect ({a}+j.val) := by decide\nend HybridFiniteLift.HC\n";(P/(m+".lean")).write_text(s,encoding="utf-8");return m
def main():
 limit=int(sys.argv[1]) if len(sys.argv)>1 else 430
 path=P/"hc_lane_state.json";s=json.loads(path.read_bytes()) if path.exists() else dict(todo=[[i,min(40,720-i)] for i in range(0,720,40)],done=[],split=[])
 def save():path.write_text(json.dumps(s,indent=1),encoding="utf-8")
 start=time.monotonic()
 while s["todo"] and time.monotonic()-start<limit:
  a,n=s["todo"][0];m=write(a,n);save();print(m,flush=True)
  if not completed(m):
   try:run(m)
   except (SystemExit,subprocess.TimeoutExpired):
    log=P/(m+".log");err=log.read_text(encoding="utf-8") if log.exists() else ""
    if err.strip() and "timeout" not in err and "recursion" not in err:raise
    if n<=4:raise
    k=n//2;s["todo"][:1]=[[a,k],[a+k,n-k]];s["split"].append([a,n]);save();continue
  s["done"].append([a,n]);s["todo"].pop(0);save()
 print(len(s["done"]),len(s["todo"]))
if __name__=="__main__":main()

