import os
for v in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","MKL_NUM_THREADS"):os.environ[v]="1"
from pathlib import Path
from fractions import Fraction as F
import json
work=Path(__file__).resolve().parent
h=work.parents[1]
out={}
for tag in ("121d5000","241d10000"):
 d=h/"ENTREGA_489"/("global_"+tag);meta=json.loads((d/"FREEZE.json").read_bytes());rows=[]
 for t in meta["bins"]:
  v=json.loads((d/t["proof"]).read_bytes())
  lo,hi,b=map(F,(v["lo"],v["hi"],v["b"]));margin=-F(v["exact"]);coef=F(0);count=0
  for k,w in v["active_rows"]:
   assert F(w)>0
   if k[0]=="cut_R":
    assert len(k)==2
    z=list(map(int,k[1].split(",")));assert len(z)==10
    coef+=2*hi*max(abs(i) for i in z)**2*F(w)
    count+=1
   assert k[0] not in ("mincut","cut_R_B09")
  reduction=min(F(1,25),margin/(2*coef)) if coef else F(1,25)
  rows.append(dict(lo=str(lo),hi=str(hi),b=str(b),cut_root_rows=count,
    original_margin=str(margin),slope=str(coef),floor_decrease=str(reduction),
    sufficient_floor=str(F(1,25)-reduction),remaining_contradiction=str(margin-coef*reduction)))
  assert margin-coef*reduction>0
 out[tag]=rows
for k,ss in out.items():
 print(k,[(x["cut_root_rows"],"%.9g"%float(F(x["floor_decrease"]))) for x in ss])
(work/"slab_cut_sensitivity.json").write_text(json.dumps(out,indent=2),"utf8")
