"""Run and independently verify a pair of case programs with physically signed second-quartet budgets."""
import os
for opt in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","MKL_NUM_THREADS"):os.environ[opt]="3"
from fractions import Fraction as F
import sys,hashlib
import numpy as np
from scalar_branch import gate_data,raw,name,solve,ROOT,R,prior,read,put,audit
from branch_markers import quote,rows

def scope(tag,b,I):
    data=gate_data(tag);l,h=map(lambda v:F(v.replace("d","/")),tag.split("_")[1:3])
    mask=data["mask"];t=F(data["t"])
    prefix="x"+hashlib.sha256(repr((tag,b,I,mask,t)).encode()).hexdigest()[:12]
    return l,h,mask,t,prefix
def trial(tag,b,I,side):
    l,h,mask,t,prefix=scope(tag,b,I)
    special,diagnosis=rows(tag,b,l,h,I,mask,t,side)
    extra=[(name(mask,t,side,j),*raw(mask,t,side,j)) for j in range(7)]+special
    put(R/(prefix+side+"_selected.json"),dict(b=b,l=l,h=h,I=I,mask=mask,t=t,side=side,diagnosis=diagnosis,keys=[k for k,a,d in extra]))
    print("case markers",side,diagnosis,flush=True)
    solve(b,I,"branch4/"+prefix+side,[l,h],extra,10)
def replay(tag,b,I):
    import floor_union as fu,verify_floor
    l,h,mask,t,prefix=scope(tag,b,I)
    receipts={}
    for side in ("hi","lo"):
        part=R/(prefix+side+"_partition.json")
        if not part.is_file() or not read(part)["accepted"]:continue
        n=read(part)["accepted"][0][0];p=ROOT/(n+".json");src=read(p)
        assert [F(src[k]) for k in ("b","lo","hi","minimum_cut_cost")]==[b,l,h,I]
        assert not any(key[0].startswith("OB4_") for key,wt in src["active_rows"])
        allowed={name(mask,t,side,j):j for j in range(7)}
        old=verify_floor.c4.extra
        def ext(k,bb,ll,hh):
            if k.startswith(("B4S_","BR4_")):
                assert (b,l,h)==(bb,ll,hh)
                if k.startswith("B4S_"):a,d=raw(mask,t,side,allowed[k],True)
                else:a,d=quote(k,b,l,h,I,mask,t,side,True)
                return a*F(1,d)
            return old(k,bb,ll,hh)
        verify_floor.c4.extra=ext
        try:fu.enhanced(p,I)
        finally:verify_floor.c4.extra=old
        rec=fu.P/("external_counter_audit_"+p.name)
        rr=read(rec);assert rr["differences"]==0 and F(rr["certified_max"])<0 and rr["columns"]==src["columns"] and audit.digest(p)==rr["dual_sha"]
        receipts[side]=dict(file=p.name,sha=audit.digest(p),audit=rec.name,audit_sha=audit.digest(rec),terms=len(src["active_rows"]),maximum=rr["certified_max"])
    report=dict(b=b,lo=l,hi=h,I=I,mask=mask,pivot=t,branches=receipts,exhaustive=len(receipts)==2,source=tag)
    put(R/(prefix+"_replay.json"),report);print(tag,"replayed",len(receipts),flush=True)
if __name__=="__main__":
    mode,tag,b,i=sys.argv[1:5];b=F(b);i=F(i)
    if mode=="solve":trial(tag,b,i,sys.argv[5])
    elif mode=="verify":replay(tag,b,i)
    else:raise ValueError(mode)
