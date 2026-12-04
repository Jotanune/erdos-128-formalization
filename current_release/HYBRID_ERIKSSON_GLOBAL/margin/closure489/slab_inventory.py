import os
for v in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","MKL_NUM_THREADS"):os.environ[v]="1"
import json,re
from collections import Counter
from pathlib import Path
from fractions import Fraction as F
work=Path(__file__).resolve().parent
hybrid=work.parents[1]
def family(s):
    if s.startswith("t4_") or s.startswith("t5_") or s.startswith("t6_"):return s.split("_")[0]
    if s.startswith("gram"):return "gram"
    if re.match(r'^cut_\d+_',s):return "cut_flags"
    if s.startswith("cut_R"):return "cut_R"
    return s.split("_")[0]
out={};allf=set()
for target in ("121d5000","241d10000"):
    path=hybrid/"ENTREGA_489"/("global_"+target)
    meta=json.loads((path/"FREEZE.json").read_bytes());out[target]=[]
    for slot in meta["bins"]:
        cert=json.loads((path/slot["proof"]).read_bytes())
        fs=Counter(); samples={};weighted=Counter()
        for label,ww in cert["active_rows"]:
            ff=family(label[0]);fs[ff]+=1;samples.setdefault(ff,label[0]);weighted[ff]+=F(ww);allf.add(label[0])
            assert F(ww)>0
        out[target].append(dict(lo=cert["lo"],hi=cert["hi"],margin=str(-F(cert["exact"])),families=fs,weights={s:str(v) for s,v in weighted.items()},samples=samples))
(work/"slab_scope_inventory.json").write_text(json.dumps(out,indent=2),"utf8")
for k,bs in out.items():
 print(k,sorted(set().union(*(b["families"] for b in bs))))
print("keys",[(k,next(x for x in sorted(allf) if family(x)==k)[:110]) for k in sorted({family(x) for x in allf})])
