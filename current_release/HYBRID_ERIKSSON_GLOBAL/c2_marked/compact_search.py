"""Adaptive master seeded only by exact neighboring portfolios, with a persistent simplex basis."""
import os
for opt in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","MKL_NUM_THREADS"):os.environ[opt]="3"
import active_transfer as api,warm_simplex,compressed_gram,product_check,fractional_root
from c6_window import *
from pathlib import Path
from functools import lru_cache
import numpy as np
import math
def run(b,I,tag,points,additional=None,steps=12):
    slabs.oldfetch_c4=slabs.fetch;cw.imported0=cw.imported
    recipes=rl.recipes
    def all_lines(floor):
        out=recipes(floor);out["diluted"]=(-2*floor,F(1,2),-F(1,2),-F(1,2)+2*F(12,491),2*F(443,12275),F(0),F(0));return out
    rl.recipes=all_lines
    front=[];seeds=[]
    for p in ROOT.glob("*_*_*.json"):
        seg=p.name.split("_")
        if len(seg)!=3 or not seg[-1][0].isdigit():continue
        try:lo,hi=F(seg[1].replace("d","/")),F(seg[2][:-5].replace("d","/"))
        except (ValueError,ZeroDivisionError):continue
        if F(1,10)<lo<hi and "active_rows" in read(p):front.append((lo,hi,p))
    for p in ROOT.glob("*_primal.npz"):
        seg=p.stem.split("_")
        if len(seg)!=4:continue
        try:a,z=map(lambda x:F(x.replace("d","/")),seg[1:3])
        except ValueError:continue
        seeds.append((a,z,p))
    import floor_union
    for a,z,p,f in floor_union.gather():
        if p.parent!=ROOT:front.append((a,z,p))
    base_keys=read(ROOT/"product_gate.json")["keys"]
    bank={r["family"] for p in ROOT.glob("*_fractional_root.json") for r in read(p)["rows"]}
    p4=ROOT.parent/"margin/closure489/residue_RC4_c8_directions.json"
    cuts={k for vals in read(p4).values() for k in vals}
    acc=[];opened=[];archive=[]
    for l,h in zip(points,points[1:]):
        name=tag+"_"+str(l).replace("/","d")+"_"+str(h).replace("/","d")
        def dist(z):return abs(z[0]+z[1]-l-h)+abs(z[1]-z[0]-h+l)/3
        base={}
        for _,_,p in sorted(front,key=dist)[:11]:api.fill(base,p,b,l,h,I)
        for key in base_keys:
            k,v,d=product_check.production(key,b);base[(k,)]=(v[:,None],(F(1),),d)
        for key in bank:
            k,v,d=fractional_root.row(key,b,h,I);base[(k,)]=(v[:,None],(F(1),),d)
        for key in cuts:
            k,v,d=generate(key,b,h,I);base[(k,)]=(v[:,None],(F(1),),d)
        from range_four_check import get,lifted
        for path in (ROOT/"anchors").glob("*.json"):
            if len(path.stem)!=64:continue
            r=get(path)
            if b>=F(r["b"]) and I>=F(r["I"]) and F(r["lo"])<=l<h<=F(r["hi"]):
                k="LIFT4_"+path.stem;v=lifted(k,b,l,h,I);d=math.lcm(*(z.denominator for z in v))
                base[(k,)]=(np.array([int(z*d) for z in v],dtype=object)[:,None],(F(1),),d)
        import mass_cut
        for key in read(ROOT/"mass_cut_gate.json")["keys"]:
            v,d=mass_cut.row(key,b,h,I);base[(key,)]=(v[:,None],(F(1),),d)
        import six_quota
        for key in six_quota.keys():
            k,v,d=six_quota.row(key,b,l,h,I);base[(k,)]=(v[:,None],(F(1),),d)
        import quartet_rows
        for k,v,d in quartet_rows.initial(b,l,h,I):base[(k,)]=(v[:,None],(F(1),),d)
        if additional is not None:
            for k,v,d in additional:base[(k,)]=(v[:,None],(F(1),),d)
        def new(p,it):
            if it in (0,2,5):yield from six_quota.improve(p,b,l,h,I)
            for k in quartet_rows.hq.propose_float(p,l,h):yield quartet_rows.row(k,b,l,h,I)
            for k in rc.proposals(p,b,h,I,12):yield generate(k,b,h,I)
            for _,mode,v in rl.price(p,I):
                if mode!="flat":yield generate("RCOST_"+mode+"_"+".".join(map(str,v)),b,h,I)
            if it in (0,3,7):
                for k,vals in fractional_root.proposals(p,b,h,I,8):yield fractional_root.row(k,b,h,I)
        def cones(p,base):return compressed_gram.propose(p,base,l,h,b,I)[0]
        closest=min(seeds,key=lambda z:(dist(z),-z[2].stat().st_mtime))[2];p0=np.load(closest)["primal"]
        import reuse_grams
        inherited=reuse_grams.select(p0,l,h,ROOT/(name+"_directions.json"))
        prev=slabs.linprog;slabs.linprog=warm_simplex.WarmMaster(p0)
        print(name,"compact",len(base),closest.name,flush=True)
        try:
            if (ROOT/(name+".json")).is_file():r=read(ROOT/(name+".json"))
            else:r,archive=cw.solve_window(b,l,h,name,archive[-500:]+inherited,None,new,cones,True,steps,base)
        finally:slabs.linprog=prev
        if "exact" in r:
            r["minimum_cut_cost"]=str(I);put(ROOT/(name+".json"),r)
            acc.append([name,str(l),str(h),str(r["exact"])]);front.append((l,h,ROOT/(name+".json")))
        else:opened.append([name,str(l),str(h),r.get("best")])
        left=[[str(a),str(z)] for a,z in zip(points,points[1:]) if a>=h]
        put(ROOT/(tag+"_partition.json"),dict(b=b,minimum_cut_cost=I,accepted=acc,open=opened,left=left))
if __name__=="__main__":run(F(sys.argv[1]),F(sys.argv[2]),sys.argv[3],list(map(F,sys.argv[4:])))
