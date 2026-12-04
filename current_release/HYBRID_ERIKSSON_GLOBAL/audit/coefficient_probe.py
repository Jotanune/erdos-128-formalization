"""Independently unlabel the two orthogonal vise rows on all 410 ordered type coordinates.

The original column evaluator is invoked exactly as released on its original certificate and
on its one-unit perturbation. Independent formula counts uniformly ordered injections.
"""
import os
for k in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","MKL_NUM_THREADS"):os.environ[k]="1"
import contextlib,hashlib,importlib.util,itertools,json,sys,tempfile
import numpy as np
from fractions import Fraction as F
from pathlib import Path
here=Path(__file__).resolve().parent
repo=here.parent/"sources"/"second"
spec=importlib.util.spec_from_file_location("published",repo/"verify"/"verify_zero_float.py")
v=importlib.util.module_from_spec(spec);spec.loader.exec_module(v)
p=repo/"certificates"/"erdos128_n8_31_1250.json"
with (here/"probe.log").open("w") as log,contextlib.redirect_stdout(log):
    baseline,cert,graphsets=v.verify_n8(str(p),True)
    with tempfile.TemporaryDirectory(dir=here) as work:
        pp=Path(work)/"probe.json";cert["v8_2k2_a_int"]+=1;cert["v8_2k2_b_int"]+=3
        pp.write_text(json.dumps(cert),encoding="utf-8")
        modified,_,_=v.verify_n8(str(pp),True)
beta=F(cert["beta_num"],cert["beta_den"]);bn,bd=beta.numerator,beta.denominator
perm=np.array(list(itertools.permutations(range(8))),dtype=int).T
rows=[]
for adj in graphsets[8][1]:
    A=np.asarray(adj,dtype=np.int64);v0,v3,v1,v2,y,z,t,r=perm
    ok=A[v0,v3]*A[v1,v2]*(1-A[v0,v1])*(1-A[v0,v2])*(1-A[v3,v1])*(1-A[v3,v2])
    def U(t):return ((A[v0,t]+A[v3,t])!=0)*((A[v1,t]+A[v2,t])!=0)
    active=ok*A[y,z]*(1-U(y)*U(z));d2=ok*(1-U(t))*(1-U(r))
    vals=[]
    for a,b in [(v0,v3),(v1,v2)]:
        ar=U(t)*A[a,t];br=U(r)*A[b,r]
        num=int((active*(1-2*ar)*(1-2*br)*bd-8*bn*d2).sum())
        vals.append(F(num,4*bd*40320))
    rows.append(vals)
errs=[(abs((new-old)*cert["denom"]**2-(a+3*b))) for (new,old),(a,b) in zip(zip(modified,baseline),rows)]
assert max(errs)==0 and len(rows)==410 and all(a==b for a,b in rows)
report=dict(checked=410,max_error=str(max(errs)),nonzero_coordinates=sum(a!=0 or b!=0 for a,b in rows),certificate_max=str(max(baseline)),perturbed_max=str(max(modified)),unlabel_factor=1,distinct_orthogonal_unrooted_rows=len(set(a-b for a,b in rows)),orthogonal_unrooted_difference_max=str(max(abs(a-b) for a,b in rows)),increment=dict(A=1,B=3),incidence="ordered root tuple; directed rho and rU",source_sha256=hashlib.sha256(p.read_bytes()).hexdigest())
(here/"coefficient_probe.json").write_text(json.dumps(report,indent=2));print(report)

