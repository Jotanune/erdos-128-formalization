"""Evaluate the physical cut floor of a hypothetical high-beta graph across ordinary density intervals."""
import os
for opt in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","MKL_NUM_THREADS"):os.environ[opt]="3"
from ratchet_window import *
from pathlib import Path
import math,inspect,hashlib
def floor_catalog(b,h,I,original):
    base=original(b,h);out={}
    for k,(A,co,d) in base.items():
        if k[0]=="cut_R":
            assert tuple(co)[:1]==(-F(2,25),)
            co=(-2*I,)+tuple(co[1:])
        elif k[0]=="mincut":
            assert tuple(co)==(F(1,2),-F(1,25));co=(F(1,2),-I)
        out[k]=(A,co,d)
    return out
def run(b,I,tag,points):
    assert F(1,50)<b<F(3,125) and F(0)<I<=F(1,25)
    assert all(8*b<=l<h<=F(1,2) for l,h in zip(points,points[1:]))
    start=time.monotonic();slabs.oldfetch_c4=slabs.fetch;cw.imported0=cw.imported
    parents=[p for p in (ROOT.glob("c5window*.json")) if p.name.count("_")==2 and not p.name.endswith("_trace.json")]
    # Use only actually certified directions. Every price is reset at the new parameters.
    rows=from_slab([p for p in parents if p.name.split("_")[-1][0].isdigit() and "active_rows" in read(p)])
    slabs.fetch=lambda:rows
    orig=slabs.catalog;slabs.catalog=lambda b,h:floor_catalog(b,h,I,orig)
    front=list(zip(points,points[1:]));archive=[];accepted=[];open_=[]
    for l,h in front:
        name=tag+"_"+str(l).replace("/","d")+"_"+str(h).replace("/","d")
        if (ROOT/(name+".json")).is_file():r=read(ROOT/(name+".json"))
        else:r,archive=cw.solve_window(b,l,h,name,archive)
        if "exact" in r:
            r["minimum_cut_cost"]=str(I);put(ROOT/(name+".json"),r)
            accepted.append([name,str(l),str(h),str(r["exact"])])
        else:open_.append([name,str(l),str(h),r.get("best")])
        left=[[str(a),str(z)] for a,z in front if not any((F(x[1]),F(x[2]))==(a,z) for x in accepted+open_)]
        put(ROOT/(tag+"_partition.json"),dict(b=b,minimum_cut_cost=I,accepted=accepted,open=open_,left=left,seconds=time.monotonic()-start))
if __name__=="__main__":run(F(sys.argv[1]),F(sys.argv[2]),sys.argv[3],list(map(F,sys.argv[4:])))
