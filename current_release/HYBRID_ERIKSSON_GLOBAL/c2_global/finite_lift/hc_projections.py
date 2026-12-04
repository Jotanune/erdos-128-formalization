from pathlib import Path
import os,json,time,subprocess,sys
for k in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","MKL_NUM_THREADS"): os.environ[k]="1"
from coverage_jobs import run,completed
P=Path(__file__).resolve().parent
def nm(step):
 side,k,n=step
 return f"HCProjection{k}" if side=="outer" else f"HCInput{k}N{n}"
def emit(s):
 side,k,n=s;m=nm(s)
 if side=="outer":
  a,b=divmod(k,7);old=(P/(f"HCPlaneData{k}.lean")).read_text(encoding="utf-8")
  d=old.split("namespace HybridFiniteLift.HC.Vertical",1)[1].split("end HybridFiniteLift.HC.Vertical",1)[0].replace(f"outerSlice{k}",f"dataset{k}").replace(f"outerCache{k}",f"cache{k}")
  src="import HCPlaneCheck\nnamespace HybridFiniteLift.HC.Vertical\nset_option maxHeartbeats 0\nset_option exponentiation.threshold 2048\n"+d
  src+=f"theorem passed{k} : GeometryOK (decodeGeometry dataset{k}) original {a} (otherSlot {a} {b}) := cached_geometry _ cache{k} _ _ (by decide) (by decide)\n"
 else:
  src=f"import HCPlaneCheck\nnamespace HybridFiniteLift.HC.Vertical\nset_option maxHeartbeats 0\nset_option maxRecDepth 200000\ntheorem ok{m} : ∀ j : Fin {n},inputOK ({k}+j.val) := by decide\n"
 (P/(m+".lean")).write_text(src+"end HybridFiniteLift.HC.Vertical\n",encoding="utf-8");return m
def main():
 limit=int(sys.argv[1]) if len(sys.argv)>1 else 430;f=P/"hc_plane_state.json"
 if f.exists():s=json.loads(f.read_bytes())
 else:
  seq=[["outer",k,1] for k in range(56)];inputs=[["input",k,min(20,410-k)] for k in range(0,410,20)]
  merged=[]
  for j in range(0,56,2):
   merged+=seq[j:j+2]
   if j//2<len(inputs):merged.append(inputs[j//2])
  s=dict(todo=merged,done=[],split=[])
 def save():f.write_text(json.dumps(s,indent=1),encoding="utf-8")
 t=time.monotonic()
 while s["todo"] and time.monotonic()-t<limit:
  block=s["todo"][0];m=emit(block);save();print(m,flush=True)
  if not completed(m):
   try:run(m)
   except (SystemExit,subprocess.TimeoutExpired):
    log=P/(m+".log");err=log.read_text(encoding="utf-8") if log.exists() else ""
    if err.strip() and "timeout" not in err and "recursion" not in err:raise
    kind,k,n=block
    if n==1:raise
    mid=n//2;s["todo"][:1]=[[kind,k,mid],[kind,k+mid,n-mid]];s["split"].append(block);save();continue
  s["done"].append(block);s["todo"].pop(0);save()
 print(len(s["done"]),len(s["todo"]),flush=True)
if __name__=="__main__":main()

