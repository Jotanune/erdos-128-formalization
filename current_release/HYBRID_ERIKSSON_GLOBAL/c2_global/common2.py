import os
for v in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","MKL_NUM_THREADS"):os.environ[v]="1"
from pathlib import Path
import sys
HERE=Path(__file__).resolve().parent
OLD=HERE.parent/"global";ROOT=HERE.parent.parent
sys.path.insert(0,str(OLD))
from common import *
def localout(name,obj):
    (HERE/name).write_text(json.dumps(obj,indent=1,default=str),encoding="utf-8")
def locread(name):return json.loads((HERE/name).read_bytes())
def primals():
    for k in ("master_EG_489_20000_d","EL_489_20000","ER_489_20000","E_489_20000","master_GU_24773_1000000_d"):
        w=np.load(OLD/(k+".npz"))["primal"];yield k,w
def coeffs():
    arms=json.loads((ROOT/"nexus_region4/cycle_086/slopes.json").read_bytes());d=[("C060a",F(89,250),F(3557,100000)),("C060b",F(161,250),F(7559,100000))]
    for a in arms:
        if not a["quiet"]:d.append(("C086"+a["id"],F(a["m"]),F(a["n"])))
    return {nm:(m,n) for nm,m,n in d}
