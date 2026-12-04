"""Replay both independent projections of a closed density and minimum-cut slab."""
import os
for v in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","MKL_NUM_THREADS"):os.environ[v]="1"
import sys,json,time,hashlib
from pathlib import Path
from fractions import Fraction as Q
import gate_v12 as gate, check_v12 as check
here=Path(__file__).parent.resolve()
def name(T,I,l,h,il):
    return "v12_bound_"+"_".join(str(v).replace("/","d") for v in [T,I,l,h,il])+".json"
def run(T,I,l,h,il=Q(0)):
    assert Q(0)<=l<=h<=1 and 0<=il<I<=Q(2,47)
    from sign_budget_v9 import sign_first
    sign=sign_first(T,I,l,h,il)

    counts,p,failed=gate.walk(T,I,h,maxdepth=24,il=il,rho_lo=l)
    if failed:raise AssertionError(("unresolved",failed[:1]))
    r=check.replay(T,I,h,il=il,rho_lo=l)
    assert (p is None and counts.get("proved",0)==0 or p>0) and Q(r["minimum"])>0
    files=[here/"joint_check_v12.py",here/"joint_rows_v12.py",here/"joint_variance_first.py",here/"joint_variance_second.py",here/"gate_v3.py",here/"check_v12.py",here/"gate_v12.py",here/"joint_check.py",here/"joint_rows.py",here/"sign_budget_v9.py",here/"sign_verify_v9.py",here/"gate_v3.py",here/"check_v3.py",here/"verify_v12.py",here.parent/"independent.py",here.parent/"certify.py"]
    doc={"T":str(T),"rho":[str(l),str(h)],"cut":[str(il),str(I)],"first":{"sigma":sign,"counts":counts,"margin":str(p)},"second":r,"sha256":{f.name:hashlib.sha256(f.read_bytes()).hexdigest() for f in files}}
    out=here/name(T,I,l,h,il);out.write_text(json.dumps(doc,indent=2))
    print("verified",out.name,counts,r["verified"],"min gaps",float(p) if p is not None else "all-infeasible",float(Q(r["minimum"])),flush=True)
if __name__=="__main__":
    for job in sys.argv[1:]:
        run(*(Q(s) for s in job.split(",")))






