"""Integrate physically and independently checked rooted cost squares in an adaptive price master."""
import os
for opt in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","MKL_NUM_THREADS"):os.environ[opt]="3"
from c5_floor import *
import rooted_cut as rc,residual_lines as rl
def generate(key,b,h,I):
    if key.startswith("RC4_"):return rc.row(key,b,h,I)
    fam,mode,ds=key.split("_");assert fam=="RCOST"
    v=list(map(int,ds.split(".")));raw,d=rl.coefficient(mode,v,I)
    return key,raw,d
def campaign(b,I,tag,points):
    assert 8*b<=min(points)<max(points)<=F(1,2)
    slabs.oldfetch_c4=slabs.fetch;cw.imported0=cw.imported
    paths=[]
    for pat in ("c5window*.json","floor239*.json","c6*.json","c8*.json"):
        paths.extend(p for p in ROOT.glob(pat) if p.name.count("_")==2 and p.name.split("_")[-1][0].isdigit() and "active_rows" in read(p))
    pool=from_slab(paths);slabs.fetch=lambda:pool
    orig=slabs.catalog;slabs.catalog=lambda b,h:floor_catalog(b,h,I,orig)
    verified=read(ROOT/"floor239out_3197d10000_13d40_cut_squares_replay.json")
    assert verified["differences"]==0 and verified["compared"]==7380
    controls=read(ROOT/"floor239out_3197d10000_13d40_cut_squares_physical.json");assert len(controls)==6
    bank={x["family"] for p in ROOT.glob("*_cut_squares.json") for x in read(p)["rows"]}
    for p in ROOT.glob("*_residual_lines.json"):
        for r in read(p)["rows"]:
            if r["mode"]!="flat":bank.add("RCOST_"+r["mode"]+"_"+".".join(map(str,r["v"])))
    for path in paths:
        for lab,mu in read(path)["active_rows"]:
            if len(lab)==1 and lab[0].startswith(("RC4_","RCOST_")):bank.add(lab[0])
    archives=[];acc=[];opened=[]
    for l,h in zip(points,points[1:]):
        name=tag+"_"+str(l).replace("/","d")+"_"+str(h).replace("/","d")
        def seed():
            for n in sorted(bank):yield generate(n,b,h,I)
        def new(p,it):
            newly=set(rc.proposals(p,b,h,I,16))
            for val,mode,w in rl.price(p,I):
                if mode!="flat":newly.add("RCOST_"+mode+"_"+".".join(map(str,w)))
            for key in sorted(newly):yield generate(key,b,h,I)
            bank.update(newly)
        if (ROOT/(name+".json")).is_file():r=read(ROOT/(name+".json"))
        else:r,archives=cw.solve_window(b,l,h,name,archives,seed,new)
        if "exact" in r:r["minimum_cut_cost"]=str(I);put(ROOT/(name+".json"),r);acc.append([name,str(l),str(h),str(r["exact"])])
        else:opened.append([name,str(l),str(h),r.get("best")])
        left=[[str(a),str(z)] for a,z in zip(points,points[1:]) if not any((F(x[1]),F(x[2]))==(a,z) for x in acc+opened)]
        put(ROOT/(tag+"_partition.json"),dict(b=b,minimum_cut_cost=I,accepted=acc,open=opened,left=left))
if __name__=="__main__":campaign(F(sys.argv[1]),F(sys.argv[2]),sys.argv[3],list(map(F,sys.argv[4:])))
