from pathlib import Path
import os,json,sys,inspect,gzip,pickle
for k in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","MKL_NUM_THREADS"):os.environ[k]="3"
from fractions import Fraction as F
H=Path(__file__).resolve().parents[1];C=H/"c2_global";ME=H/"c2_marked"
sys.path.insert(0,str(C))
import edge_flags as edge,halfcut,trial,replay
from global_sdp import ucoeff
from export_sos import evaluate
def read(p):return json.loads(p.read_bytes())
def main(b):
    ref=read(H/"ENTREGA_489"/"external_counter_fullH.json");args={p["family"]:p for p in ref["params"]}
    rules=read(H/"ENTREGA_489"/"fullH_dual.json");old=F(489,20000)
    for r in rules:
        k=r["family"]
        if k in ("nebase","edgesh"):
            assert list(map(F,r["coeff"]))==[1,-old];r["coeff"]=["1",str(-b)]
        elif k in args:
            p=args[k];cap=F(p["cap"]) if p["cap"] else None;params=[F(p[key]) for key in ("d","k","lam")]
            assert list(map(F,r["coeff"]))==ucoeff(old,*params,cap)
            r["coeff"]=[str(z) for z in ucoeff(b,*params,cap)]
        else:
            assert k.startswith(("HC_","C086","C060a","variance_edge_","gram_","cut_","density_lo_")),k
    edge.T=halfcut.T=trial.T=b
    # Unused tilt and extra rows are intentionally absent from the certificate.
    lo,hi=F(151,500),F(3197,10000)
    allnew=replay.generated(rules,lo,hi)
    with gzip.open(H/"global"/"master_EG_489_20000_catalog.pkl.gz","rb") as s:tables=pickle.load(s)[2]
    allnew={**tables,**allnew}
    for r in rules:
        if r["family"] in allnew:r["den"]=int(allnew[r["family"]][1])
    ns=dict(evaluate.__globals__);old_load=ns["loadp"];ns["loadp"]=lambda name:(None,None,allnew) if name=="retarget_catalog.pkl.gz" else old_load(name)
    exec(inspect.getsource(evaluate),ns);v=ns["evaluate"](rules,"retarget")
    if b==old:assert list(map(F,ref["columns"]))==v
    name="retarget_"+str(b).replace("/","d")
    rec=dict(target=str(b),scope="same 489 residual hypotheses only until separately transferred at target",domain=[str(lo),str(hi)],terms=len(rules),worst=str(max(v)),negative=sum(x<0 for x in v),rules=rules,ceilings=list(map(str,v)))
    (ME/(name+".json")).write_text(json.dumps(rec,indent=1),"utf-8")
    print(b,len(rules),max(v),float(max(v)),sum(x<0 for x in v),flush=True)
if __name__=="__main__":
    for t in sys.argv[1:]:main(F(t))

