"""Remove a physical family from the actual rational dual without changing any other multiplier."""
import os
for opt in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","MKL_NUM_THREADS"):os.environ[opt]="3"
from pathlib import Path
from fractions import Fraction as F
import sys,json,hashlib,time
import numpy as np
D=Path(__file__).resolve().parent;H=D.parent
sys.path.insert(0,str(H/"c2_marked"))
from fractional_root_check import checked

def read(path):return json.loads(path.read_bytes())
def main(b):
    tag=str(b).replace("/","d");manifest=D/("world_"+tag)/"FREEZE.json";m=read(manifest);start=time.monotonic();rr=[]
    for r in m["bins"]:
        v=read(H/r["proof"]);prices=np.array(list(map(F,v["columns"])),dtype=object)
        if not any(k[0].startswith("FRC4_") for k,w in v["active_rows"]):continue
        loss=np.zeros(410,dtype=object);ct=0
        for key,w in v["active_rows"]:
            if key[0].startswith("FRC4_"):
                loss+=F(w)*np.array(checked(key[0],F(v["b"]),F(v["hi"]),F(v["minimum_cut_cost"])),dtype=object);ct+=1
        stripped=prices-loss;rr.append(dict(name=Path(r["proof"]).stem,terms_removed=ct,maximum_before=str(max(prices)),maximum_after=str(max(stripped)),hosts_losing_strict_negativity=sum(x>=0 for x in stripped)))
    out=dict(target=str(b),mode="exact fixed multipliers, all 410 hosts per affected interval",frozen_sha=hashlib.sha256(manifest.read_bytes()).hexdigest(),affected=rr,unaffected=len(m["bins"])-len(rr),seconds=time.monotonic()-start)
    (D/("ablation_FRC4_"+tag+".json")).write_text(json.dumps(out,indent=2),"utf8");print([(r["name"],r["hosts_losing_strict_negativity"]) for r in rr])
if __name__=="__main__":main(F(sys.argv[1]))
