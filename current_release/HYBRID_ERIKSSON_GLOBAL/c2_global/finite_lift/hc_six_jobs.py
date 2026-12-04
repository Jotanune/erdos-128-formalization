from pathlib import Path
import os,json,time,subprocess,sys
for k in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","MKL_NUM_THREADS"): os.environ[k]="1"
from coverage_jobs import run,completed
P=Path(__file__).resolve().parent
raw=json.loads((P/"hc_six_data.json").read_bytes());mat=raw["matrices"]
def name(j,a,n):
 return ("RankBank" if j==-1 else "SixCore"+str(j))+"At"+str(a)+"N"+str(n)
def statement(j,x):
 if j==-1:return f"rankCorrect ({x})"
 return f"imagesCorrect {mat[j]} coreImages{j} ({x})"
def emit(j,a,n):
 m=name(j,a,n);(P/(m+".lean")).write_text(f"import HCSixCore\nnamespace HybridFiniteLift.HC\nset_option maxHeartbeats 0\nset_option maxRecDepth 200000\ntheorem ok{m} : ∀ t : Fin {n}, {statement(j,str(a)+'+t.val')} := by decide\nend HybridFiniteLift.HC\n",encoding="utf-8");return m
def main():
 limit=int(sys.argv[1]) if len(sys.argv)>1 else 450
 path=P/"hc_six_state.json"
 active=list(dict.fromkeys(raw["active"]));priority=[-1]+active+[j for j in range(38) if j not in active]
 if path.exists():s=json.loads(path.read_bytes())
 else:s=dict(todo=[[j,0,720] for j in priority],done=[],split=[])
 def save():path.write_text(json.dumps(s,indent=1),encoding="utf-8")
 start=time.monotonic()
 while s["todo"] and time.monotonic()-start<limit:
  block=s["todo"][0];j,a,n=block;m=emit(*block);save();print("checking",m,flush=True)
  if not completed(m):
   try:run(m)
   except (SystemExit,subprocess.TimeoutExpired):
    log=P/(m+".log");err=log.read_text(encoding="utf-8") if log.exists() else ""
    if err.strip() and "timeout" not in err and "recursion" not in err:raise
    if n<=32:raise
    t=n//2;s["todo"][:1]=[[j,a,t],[j,a+t,n-t]];s["split"].append(block);save();continue
  s["done"].append(block);s["todo"].pop(0);save()
 print("done",len(s["done"]),"pending",len(s["todo"]),flush=True)
if __name__=="__main__":main()

