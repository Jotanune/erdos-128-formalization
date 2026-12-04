"""Retarget the active bound to a lower threshold under an explicit cheap-cut premise."""
import os
for opt in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","MKL_NUM_THREADS"):os.environ[opt]="3"
import c5_window as cw
from c4_portfolio import cm,slabs,put,read,F,ROOT
from functools import lru_cache
import sys,time
def from_slab(bands):
    baseline=cw.imported0()
    seen=set()
    for path in bands:
        if not path.exists():continue
        for label,w in read(path)["active_rows"]:
            if len(label)==4 and label[1]=="S":
                key,kind,v,co=label
                sig=(key,tuple(v),tuple(co))
                if sig not in seen:baseline.append(dict(family=key,kind="S",V=[v],coeff=co));seen.add(sig)
            elif len(label)==2 and isinstance(label[-1],str) and "," in label[-1]:
                key,s=label
                baseline.append(dict(family=key+"_"+s,kind="L",index=0,coeff=["1"]))
    return baseline
def campaign(b,tag):
    assert F(1,50)<b<F(3,125)
    prev=read(ROOT/"c5window240_partition.json")
    windows=sorted([(F(l),F(h),name) for name,l,h,m in prev["accepted"]]+[(F(l),F(h),name) for name,l,h,m in prev["open"]])
    assert windows[0][0]==F(1243,5000) and windows[-1][1]==F(3197,10000) and all(j[1]==k[0] for j,k in zip(windows,windows[1:]))
    slabs.oldfetch_c4=slabs.fetch;cw.imported0=cw.imported
    rows=from_slab([ROOT/(name+".json") for _,_,name in windows if (ROOT/(name+".json")).is_file() and "active_rows" in read(ROOT/(name+".json"))])
    slabs.fetch=lambda:rows
    accepted=[];attempted=[];archive=[]
    for l,h,parent in sorted(windows,key=lambda z:z[0]):
        name=tag+"_"+str(l).replace("/","d")+"_"+str(h).replace("/","d")
        if (ROOT/(name+".json")).exists():r=read(ROOT/(name+".json"))
        else:r,archive=cw.solve_window(b,l,h,name,archive)
        if "exact" in r:accepted.append([name,str(l),str(h),str(r["exact"])])
        else:attempted.append([name,str(l),str(h),r.get("best")])
        left=[[str(l0),str(h0)] for l0,h0,_ in windows if not any((F(x[1]),F(x[2]))==(l0,h0) for x in accepted+attempted)]
        put(ROOT/(tag+"_partition.json"),dict(b=b,density_region_only=True,assumes_all_cuts_at_least="1/25",accepted=accepted,open=attempted,left=left))
if __name__=="__main__":campaign(F(sys.argv[1]),sys.argv[2])
