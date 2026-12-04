"""Audit an exact interval cover from the trivial lower density bound to Mantel."""
import os
for opt in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","MKL_NUM_THREADS"):os.environ[opt]="3"
from verify_post240 import P,C,H,F,hashlib,sys,json,verify_one
import verify_floor, rooted_cut_verify,c4_portfolio
from collections import defaultdict
import numpy as np
from pathlib import Path
def read(p):return json.loads(p.read_bytes())
def put(p,x):p.write_text(json.dumps(x,default=str,indent=2),"utf8")
def enhanced(path,I):
    old=verify_floor.c4.extra
    def extra(key,b,l,h):
        if key.startswith("MCT_"):
            from mass_cut import row
            v,d=row(key,b,h,I,True);return v*F(1,d)
        if key.startswith("FRC6_"):
            from six_quota import audited
            return audited(key,b,l,h,I)
        if key.startswith(("HQ4_","S4P_")):
            from quartet_rows import audited
            return audited(key,b,l,h,I)
        if key.startswith("OB4_"):
            from range_four_check import obj
            return obj(key)
        if key.startswith("LIFT4_"):
            from range_four_check import lifted
            return lifted(key,b,l,h,I)
        if key.startswith("IP4_"):
            from product_check import checked
            return np.array(checked(key,b),dtype=object)
        if key.startswith("FRC4_"):
            from fractional_root_check import checked
            return np.array(checked(key,b,h,I),dtype=object)
        if key.startswith("RC4_"):return np.array(rooted_cut_verify.checked(key,b,h,I),dtype=object)
        if key.startswith("RCOST_"):
            _,mode,ds=key.split("_")
            pairs={"low":(F(18421,520525),F(600,20821)),"high":(F(49741,943525),-F(1200,37741)),"random":(F(0),F(1,4))}
            pairs["diluted"]=(F(443,12275),F(12,491))
            a,d=pairs[mode];co=(-2*I,F(1,2),-F(1,2),-F(1,2)+2*d,2*a,F(0),F(0))
            K=c4_portfolio.slabs.repo()[4]
            v=np.array([int(x) for x in ds.split(".")],dtype=object);assert len(v)==10
            return sum(c*((K[:,:,i].astype(object)@(v[:,None]*v[None,:]).ravel())) for i,c in enumerate(co) if c)/F(40320)
        return old(key,b,l,h)
    verify_floor.c4.extra=extra
    try:verify_floor.check(path,I)
    finally:verify_floor.c4.extra=old
def gather():
    b=F(239,10000);I=F(198749,5000000);rows=[]
    for name,l,h,m in read(P/"world_frontier_239d10000.json")["accepted"]:rows.append((F(l),F(h),P/(name+".json"),False))
    p=C/"worldDynamic_239d10000_8d25_13d40.json"
    if p.exists():rows.append((F(8,25),F(13,40),p,False))
    for tag in ("floor239central","floor239out","c6gap239","c6mid239","c6mid239b","c6mid239c","c6mid239d"):
        f=C/(tag+"_partition.json")
        if f.exists():
            rec=read(f);assert F(rec["minimum_cut_cost"])==I and F(rec["b"])==b
            for name,l,h,m in rec["accepted"]:rows.append((F(l),F(h),C/(name+".json"),True))
    return sorted(rows,key=lambda a:(a[0],a[1]))
def verify():
    b=F(239,10000);I=F(198749,5000000);rs=gather()
    for l,h,p,floor in rs:
        data=read(p);assert [F(data[k]) for k in ("b","lo","hi")]==[b,l,h]
        q=P/("external_counter_audit_"+p.stem+".json")
        if not q.exists() or read(q)["dual_sha"]!=hashlib.sha256(p.read_bytes()).hexdigest():
            if floor:enhanced(p,I)
            else:verify_one(p,True)
        a=read(q);assert a["differences"]==0 and F(a["certified_max"])<0
        print("checked",p.stem,flush=True)
    reached={8*b:[]}
    for l,h,p,floor in rs:
        if l in reached:reached[h]=reached[l]+[p.stem]
    segments=[];at=8*b
    for l,h,p,floor in rs:
        if l>at:segments.append([str(at),str(l)])
        at=max(h,at)
    if at<F(1,2):segments.append([str(at),"1/2"])
    put(C/"floor_union_239.json",dict(target=b,range=[8*b,F(1,2)],I=I,checked=[(l,h,p.stem,floor) for l,h,p,floor in rs],holes=segments,whole_chain=reached.get(F(1,2)),count=len(rs)))
if __name__=="__main__":verify()
