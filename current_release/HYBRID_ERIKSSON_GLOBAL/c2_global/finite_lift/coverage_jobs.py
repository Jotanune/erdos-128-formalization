from pathlib import Path
import os,json,time,subprocess,sys,hashlib,math
for k in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","MKL_NUM_THREADS"):os.environ[k]="1"
from run_lean import run
P=Path(__file__).resolve().parent
r=json.loads((P/"catalogue_witnesses.json").read_bytes());sizes=list(map(len,r["codes"]))
def segments():
    out=[]
    for n,total in enumerate(sizes[:-1]):
        width={5:7,6:5,7:4}.get(n,20)
        j=0
        while j<total:
            count=min(total-j,2 if n==7 and j<6 else width);out.append(("K",n,j,count));j+=count
    for j in range(0,410,20):out.append(("V",8,j,min(20,410-j)))
    return out
def key(block):
    side,n,a,l=block;return f"Check{side}{n}B{a}N{l}"
def statement(side,n,expr):
    if side=="K":return f"bankOK {n} (hosts{n}.getD ({expr}) 0) hosts{n+1} (programs{n}.getD ({expr}) #[])"
    return f"matrixValid 8 (hosts8.getD ({expr}) 0)"
def emit(block):
    side,n,a,l=block;m=key(block)
    src=f"""import CatalogueData
namespace HybridFiniteLift.Catalogue
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem ok{m} : ∀ j : Fin {l}, {statement(side,n,str(a)+'+j.val')} := by decide
end HybridFiniteLift.Catalogue
"""
    (P/(m+".lean")).write_text(src,encoding="utf-8")
def completed(m):
    p=P/(m+"_receipt.json")
    return p.exists() and (P/(m+".olean")).exists() and json.loads(p.read_bytes())["source"]==hashlib.sha256((P/(m+".lean")).read_bytes()).hexdigest()
def process(limit=490):
    start=time.monotonic();state=P/"job_state.json"
    rec=json.loads(state.read_bytes()) if state.exists() else dict(todo=segments(),done=[],split=[])
    def save():state.write_text(json.dumps(rec,indent=1),encoding="utf-8")
    while rec["todo"] and time.monotonic()-start<limit:
        block=rec["todo"][0];side,n,a,l=block;m=key(block);emit(block);save()
        print("starting",m,flush=True)
        if not completed(m):
            try:run(m)
            except (subprocess.TimeoutExpired,SystemExit) as exc:
                log=P/(m+".log");raw=log.read_text(encoding="utf-8") if log.exists() else ""
                if raw.strip() and "timeout" not in raw and "deep recursion" not in raw and "heartbeats" not in raw:
                    raise RuntimeError(m+" "+raw[:800])
                if l==1:raise RuntimeError(m+" singleton exceeded budget")
                t=l//2;rec["todo"][:1]=[[side,n,a,t],[side,n,a+t,l-t]];rec["split"].append(block);save();continue
        rec["done"].append(block);rec["todo"].pop(0);save()
    print("progress",len(rec["done"]),len(rec["todo"]),flush=True)
if __name__=="__main__":process(int(sys.argv[1]) if len(sys.argv)>1 else 490)

