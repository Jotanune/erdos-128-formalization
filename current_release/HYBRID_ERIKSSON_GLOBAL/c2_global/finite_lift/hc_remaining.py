"""Cross-check the 14 physical HC prices and the other 36 non-Gram prices separately."""
from pathlib import Path
import os,json,gzip,pickle,inspect,hashlib,sys
for k in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","MKL_NUM_THREADS"): os.environ[k]="1"
from fractions import Fraction as F
P=Path(__file__).resolve().parent
R=P.parent/"ratchet"
G=P.parent.parent/"global"
sys.path.insert(0,str(G))
import export_sos
def sha(f): return hashlib.sha256(f.read_bytes()).hexdigest()
def main():
 all_rows=json.loads((R/"c3w243_dual.json").read_bytes());remaining=[r for r in all_rows if not r["family"].startswith(("HC_","gram_"))]
 table=json.loads((P/"hc243_permutation_counts.json").read_bytes())
 derived={q["family"]:F(q["weight"]) for q in all_rows if q["family"].startswith("HC_")}
 hc=[sum(derived[n]*F(v[i]) for n,v in zip(table["names"],table["prices"])) for i in range(410)]
 with gzip.open(R/"c3w243_catalog.pkl.gz","rb") as f:known_extra=pickle.load(f)[2]
 fn=export_sos.evaluate;env=dict(fn.__globals__,loadp=lambda name:(None,None,known_extra))
 exec(inspect.getsource(fn),env);others=env["evaluate"](remaining,"certified_catalog")
 r50=list(map(F,json.loads((P/"remainder_receipt.json").read_bytes())["other_columns"]))
 assert all(v+t==r for v,t,r in zip(hc,others,r50))
 rec=dict(target="243/10000",dual_sha256=sha(R/"c3w243_dual.json"),gram_terms=360,hc_terms=len(derived),other_terms=len(remaining),hosts=410,max_error="0",hc_prices=list(map(str,hc)),other36_prices=list(map(str,others)))
 fn=P/"hc243_remaining36.json";fn.write_text(json.dumps(rec,indent=2),encoding="utf-8");print(len(remaining),sha(fn))
if __name__=="__main__":main()

