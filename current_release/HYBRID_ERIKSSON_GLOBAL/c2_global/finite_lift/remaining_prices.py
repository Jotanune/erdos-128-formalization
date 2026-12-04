from pathlib import Path
import os,json,gzip,pickle,inspect,hashlib,sys
for k in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","MKL_NUM_THREADS"):os.environ[k]="1"
from fractions import Fraction as F
HERE=Path(__file__).resolve().parent
G=HERE.parent.parent/"global";R=HERE.parent/"ratchet";sys.path.insert(0,str(G))
import export_sos
def main():
    source=json.loads((R/"c3w243_dual.json").read_bytes());remaining=[r for r in source if not r["family"].startswith("gram_")]
    with gzip.open(R/"c3w243_catalog.pkl.gz","rb") as f:known_extra=pickle.load(f)[2]
    func=export_sos.evaluate;env=dict(func.__globals__,loadp=lambda name:(None,None,known_extra))
    exec(inspect.getsource(func),env);q=env["evaluate"](remaining,"certified_catalog")
    gram=list(map(F,json.loads((HERE/"gram_weighted_prices.json").read_bytes())))
    total=list(map(F,json.loads((R/"c3w243_receipt.json").read_bytes())["ceilings"]))
    assert all(x+y==t for x,y,t in zip(gram,q,total)) and len(q)==410
    out=dict(gram_terms=len(source)-len(remaining),other_terms=len(remaining),hosts=410,max_error="0",
        weighted_gram_sha256=hashlib.sha256((HERE/"gram_weighted_prices.json").read_bytes()).hexdigest(),
        other_columns=list(map(str,q)))
    (HERE/"remainder_receipt.json").write_text(json.dumps(out,indent=2),encoding="utf-8");print(len(remaining),len(q),"zero error")
if __name__=="__main__":main()

