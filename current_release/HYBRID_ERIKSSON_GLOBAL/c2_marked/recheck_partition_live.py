"""Audit successive exact density certificates until the given frontier closes or stops growing."""
import os
for opt in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","MKL_NUM_THREADS"):os.environ[opt]="3"
import json,time,sys,hashlib
from pathlib import Path
import verify_c4_slab as kernel
from fractions import Fraction as F
def run(tag,seconds):
    start=time.monotonic();last=start;done=set();P=kernel.P;C=kernel.C
    while time.monotonic()-start<seconds:
        rec=json.loads((C/(tag+"_partition.json")).read_bytes())
        for name,l,h,m in rec["accepted"]:
            if name in done:continue
            p=C/(name+".json");check=P/("external_counter_audit_"+name+".json")
            if not check.exists() or json.loads(check.read_bytes())["dual_sha"]!=hashlib.sha256(p.read_bytes()).hexdigest():
                kernel.replay(p)
            a=json.loads(check.read_bytes());assert a["differences"]==0 and F(a["certified_max"])==F(m)<0
            done.add(name);last=time.monotonic();print("verified",name,len(done),flush=True)
        if not rec["open"] and not rec["left"]:
            print("partition complete",len(done),flush=True);return
        if time.monotonic()-last>180:return
        time.sleep(2)
if __name__=="__main__":run(sys.argv[1],int(sys.argv[2]))
