"""Resume the kernel build, subdividing the large conjunctions when required."""
import os
for k in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","MKL_NUM_THREADS"):os.environ[k]="1"
import json,time,sys,subprocess,re
from pathlib import Path
from hc_vertical_final import lean
from hc_vertical_jobs import write,body
from hc_projections import emit
from coverage_jobs import run,completed
P=Path(__file__).resolve().parent
def run_needed(m):
 if not completed(m):print(m,flush=True);run(m)
def safe(m):
 try:run_needed(m);return True
 except (subprocess.TimeoutExpired,SystemExit) as exc:
  f=P/(m+".log");log=f.read_text(encoding="utf-8") if f.exists() else ""
  if "error:" in log and "recursion" not in log:raise
  return False
def product(t):
 m=f"HCProducts{t}"
 if completed(m):return
 write(t)
 if safe(m):return
 pr=emit(["outer",t,1]);run_needed(pr)
 for j in [0,7]:run_needed(f"HCPrices{t}At{j}")
 write(t);run_needed(m)
def wall(a):
 m=f"HCPurchaseWall{a}"
 if completed(m):return
 if safe(m):return
 f=P/(m+".lean");txt=f.read_text(encoding="utf-8");intro=txt[:txt.index("def tilesA")];ms=[]
 for q in range(14):
  fq=m+f"Q{q}";ms.append(fq);part=txt[txt.index(f"def tilesA{a}q{q} "):]
  end=f"def tilesA{a}q{q+1} " if q<13 else "end HybridFiniteLift.HC.Vertical";part=part.split(end,1)[0]
  (P/(fq+".lean")).write_text(intro+part+"end HybridFiniteLift.HC.Vertical\n",encoding="utf-8");run_needed(fq)
 lean(m,ms,[]);run_needed(m)
def main():
 limit=int(sys.argv[1]) if len(sys.argv)>1 else 430;t0=time.monotonic();statepath=P/"hc_products_state.json"
 s=json.loads(statepath.read_bytes())
 def persist():statepath.write_text(json.dumps(s,indent=1),encoding="utf-8")
 for a in range(8):
  if time.monotonic()-t0>=limit:break
  if all(completed(f"HCProducts{7*a+b}") for b in range(7)):wall(a)
 while s["todo"] and time.monotonic()-t0<limit:
  block=s["todo"][0]
  if block[0]=="tile":
   t=block[1];product(t)
   if t%7==6:wall(t//7)
  else:run_needed(emit(block))
  s["done"].append(block);s["todo"].pop(0);persist()
 if s["todo"]:print("remaining",len(s["todo"]));return
 mods=["HCInputComplete"]+["HCQuotes"+str(q) for q in range(14)]+["HCRecordedPrices"+str(q) for q in range(14)]+["HCWeightQuote"+str(q) for q in range(14)]+["HCPhysicalAccounts"]+["HCSplitAccounts"+str(s) for s in range(0,410,40)]+["HCClosedInKernel"]
 for m in mods:
  if time.monotonic()-t0>=limit:break
  if re.fullmatch(r"HCQuotes[0-9]+",m):
   if not safe(m):
    from hc_vertical_quote_chunks import splitquote
    splitquote(int(m[8:]))
  else:run_needed(m)
 print("priced",sum(completed("HCRecordedPrices"+str(q)) for q in range(14)),"closed",completed("HCClosedInKernel"))
if __name__=="__main__":main()



