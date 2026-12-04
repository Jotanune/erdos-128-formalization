"""Bounded, serial replay of the concrete root reductions and signed purchases on 410 hosts."""
import os
for k in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","MKL_NUM_THREADS"):os.environ[k]="1"
from pathlib import Path
import time,sys,json
from coverage_jobs import run,completed
from hc_projections import emit
P=Path(__file__).resolve().parent
def body(path):
 s=path.read_text(encoding="utf-8")
 return s.split("namespace HybridFiniteLift.HC.Vertical",1)[1].split("end HybridFiniteLift.HC.Vertical",1)[0].strip()
def write(t):
 a,b=divmod(t,7);proj=f"HCProjection{t}"
 modules=["HCPrograms","HCPriceGlue"];decl=[]
 if completed(proj):modules.append(proj)
 else:
  emit(["outer",t,1]);decl.append(body(P/(proj+".lean")))
 for j in [0,7]:
  m=f"HCPrices{t}At{j}"
  if completed(m):modules.append(m)
  else:decl.append(body(P/(m+".lean")))
 for q in range(14):
  decl.append(f"def tile{t}q{q} : Tile program{q} {a} {b} := ⟨_,passed{t},paid{t}q{q}⟩")
 f=P/f"HCProducts{t}.lean"
 f.write_text("\n".join(["import "+m for m in modules]+["namespace HybridFiniteLift.HC.Vertical","set_option maxHeartbeats 0","set_option maxRecDepth 200000","set_option exponentiation.threshold 2048"]+decl+["end HybridFiniteLift.HC.Vertical"])+"\n",encoding="utf-8")
 return f.stem
def main():
 limit=int(sys.argv[1]) if len(sys.argv)>1 else 430;t0=time.monotonic();statepath=P/"hc_products_state.json"
 jobs=[]
 for t in range(56):
  jobs.append(["tile",t])
  if t<21:jobs.append(["input",t*20,min(20,410-20*t)])
 if statepath.exists():s=json.loads(statepath.read_bytes())
 else:s={"done":[],"todo":jobs}
 while s["todo"] and time.monotonic()-t0<limit:
  block=s["todo"][0]
  if block[0]=="tile":
   m="HCProducts"+str(block[1])
   if not completed(m):m=write(block[1])
  else:m=emit(block)
  if not completed(m):print(m,flush=True);run(m)
  s["done"].append(block);s["todo"].pop(0);statepath.write_text(json.dumps(s,indent=1),encoding="utf-8")
 print(len(s["done"]),len(s["todo"]))
if __name__=="__main__":main()

