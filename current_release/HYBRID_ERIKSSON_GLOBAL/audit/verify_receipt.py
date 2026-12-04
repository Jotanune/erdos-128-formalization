"""Replay the numerical instance independently by polynomial interpolation on each tile.
The five evaluations per tile prove polynomial identity since the degree is at most four.
Digest verification covers the frozen artifacts. Physical input tests can be rerun separately.
"""
import os
for variable in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","MKL_NUM_THREADS"): os.environ[variable]="1"
import hashlib,itertools,json,sys
from fractions import Fraction as F
from math import comb
from pathlib import Path
here=Path(__file__).resolve().parent
def read(name):return json.loads((here/name).read_bytes())
def sha(path):return hashlib.sha256(path.read_bytes()).hexdigest()
num=read("regional_example.json")
b,cap,w,k,lam,R,t,t0=map(F,[num[s] for s in ["b","cap","w0","kap","lambda_","R","theta_new","theta_old"]])
assert R==cap-8*b and t0==R/(R+2*w*b*lam) and 0<=t<t0<=1 and abs(F(1,2)-w)+abs(k)<=F(1,2)
end=F(0); tests=0
for start,stop,coef in num["tiles"]:
    left,right=F(start),F(stop);rr=list(map(F,coef))
    assert end==left and left<right and len(rr)==5 and min(rr)>=0
    end=right
    for i in range(5):
        h=left+(right-left)*F(i,4); y=(h-left)/(right-left)
        direct=t*R*(h+lam)**2*(1-h)-4*lam*R*h*(1-h)+8*lam*b*(w+k*h)*h*h*(1+h)
        interpolant=sum(a*comb(4,j)*y**j*(1-y)**(4-j) for j,a in enumerate(rr))
        assert direct==interpolant
        tests+=1
assert end==1
g=read("physical_gate.json")
assert all(F(row.get("row_min","0"))>=0 and F(row.get("fractional_upt_min","0"))>=0 and row.get("feature_residual","0")=="0" for row in g)
assert sum("row_min" in row for row in g)==14 and len(g)==18
v=read("coefficient_probe.json")
assert v['max_error']=='0' and v['checked']==410 and v['orthogonal_unrooted_difference_max']=='0' and F(v['certificate_max'])<0
runs=read("original_runs.json")
for key,entry in runs.items():
    first,_,which=key.partition("_")
    assert entry["exit_code"]==0 and sha(here/(key+'.log'))==entry['log_sha256']
    assert sha(here.parent/'sources'/first/'verify'/('verify_'+which+'.py'))==entry['source_sha256']
report_files=['AUDIT.md','RegionalExample.lean','RegionalUP.lean','regional_example.json','physical_gate.json','coefficient_probe.json','original_runs.json','lean_log.txt','example_lean_log.txt','saturation_original.log','physical_gate.py','coefficient_probe.py','example_certificate.py','upt.py','lean_audit.sh','run_originals.py','verify_receipt.py']
report={'sha256':{f:sha(here/f) for f in report_files},'bernstein_nodes_checked':tests,'tiles':len(num['tiles']),'theta':str(t),'rows_witnesses':sum(r.get('rows',0) for r in g),'fractional_profiles':sum(r['fractional_examples'] for r in g),'original_runs_passed':len(runs),'unrooted_matching_rows_exact':v['checked'],'unrooted_matching_distinct':v['distinct_orthogonal_unrooted_rows'],'original_saturation':'0.024758 (floating-point, finite optimization protocol)'}
if '--record' in sys.argv and not (here/'AUDIT_RECEIPT.json').exists():
    (here/'AUDIT_RECEIPT.json').write_text(json.dumps(report,indent=2),encoding='utf-8')
else:
    assert read('AUDIT_RECEIPT.json')==report
print("Exact interpolation points:",tests,"; positive-domain physical tests:",report['rows_witnesses'],"; checked SHA-256 files:",len(report_files))

