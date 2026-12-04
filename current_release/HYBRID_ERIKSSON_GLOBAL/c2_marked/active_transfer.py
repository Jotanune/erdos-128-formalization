"""Rebuild only the active rows of neighboring slabs at the target bounds, then add priced directions."""
import os
for opt in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","MKL_NUM_THREADS"):os.environ[opt]="3"
from c6_window import *
from fractions import Fraction as F
import numpy as np
from functools import lru_cache
import math
import c7_search, fractional_root

@lru_cache(None)
def source_program(path):
    data=read(path);receipt=slabs.ME/("external_counter_audit_"+path.stem+".json")
    pars=read(receipt)["params"] if receipt.is_file() else []
    return data,pars

def fill(base,path,b,l,h,I):
    data,pars=source_program(path);source_b=F(data["b"]);grams,loc,ps,_,K,bridge=slabs.repo()
    for label,mu in data["active_rows"]:
        key=label[0]
        if len(label)==4 and label[1] in ("L","S"):
            _,kind,values,old=label;v=tuple(values)
            if key.startswith("gram_"):co=(F(1),)
            elif key in ("nebase","edgebase","edgesh"):co=(F(1),-b)
            else:
                co=None
                for prm in pars:
                    if prm["family"]!=key:continue
                    dd,kk,ell=map(F,(prm["d"],prm["k"],prm["lam"]));cap=prm["cap"]
                    oldcap=cap if cap in ("mantel",None) else F(cap)
                    if list(map(F,old))!=slabs.ucoeff(source_b,dd,kk,ell,oldcap):continue
                    co=tuple(slabs.ucoeff(b,dd,kk,ell,oldcap if cap in ("mantel",None) else h));break
                if co is None:continue
            ident=(key,kind,v,co)
            if ident in base:continue
            if key.startswith("gram_"):
                _,t,idx=key.split("_");A=grams[int(t),int(idx)].tocoo();vv=np.array(v,dtype=object);z=(vv[:,None]*vv).ravel()
                tab=np.zeros(410,dtype=object);np.add.at(tab,A.row,A.data.astype(object)*z[A.col]);tab=tab[:,None]
            else:
                A=ps[key].reshape(410,-1,len(co))
                if kind=="L":tab=A[:,v[0],:]
                else:
                    vv=np.array(v,dtype=object);z=(vv[:,None]*vv).ravel()
                    tab=np.stack([A[:,:,j].astype(object)@z for j in range(len(co))],axis=1)
            base[ident]=(tab,co,40320);continue
        ident=tuple(label)
        if ident in base or key in ("lower","upper"):continue
        if key in ("HC","mincut"):
            t=label[1];sg=label[-1];v=np.array([1 if a=="+" else -1 for a in sg]);z=(v[:,None]*v).ravel()
            Q=grams[6,t];E=loc[t];N=np.asarray(Q.sum(axis=1)).ravel()
            if key=="mincut":tab=np.stack([E@((1+z)//2),N],axis=1);co=(F(1,2),-I)
            else:
                ell=F(label[2]);risk=h/2-4*b;assert risk>=0
                tab=np.stack([E.sum(axis=1),E@z,N,Q@z],axis=1);co=(F(1,4),F(1,4),risk*ell/2-2*b,risk/(2*ell)-2*b)
            base[ident]=(tab,co,40320)
        elif len(label)==2:
            vv=np.array(list(map(int,label[1].split(","))),dtype=object);z=(vv[:,None]*vv).ravel()
            co=(-4*b,F(1,2),-F(1,2),F(0),F(0),F(0),F(0))
            if key=="variance_edge":co=co[:5]+(-4*b,4*b)
            elif key=="cut_R":co=(-2*I,F(1,2),-F(1,2),-F(1,2),F(4,47),F(0),F(0))
            else:
                m,n=slabs.edge.coeffs()[key];co=co[:3]+(-m/2,n,F(0),F(0))
            base[ident]=(np.stack([K[:,:,j].astype(object)@z for j in range(7)],axis=1),co,40320)
        else:
            assert len(label)==1
            try:
                if key.startswith("MCT_"):
                    import mass_cut
                    raw,d=mass_cut.row(key,b,h,I)
                elif key.startswith("FRC6_"):
                    import six_quota
                    _,raw,d=six_quota.row(key,b,l,h,I)
                elif key.startswith(("HQ4_","S4P_")):
                    import quartet_rows
                    _,raw,d=quartet_rows.row(key,b,l,h,I)
                elif key.startswith("LIFT4_"):
                    from range_four_check import get,lifted
                    scope=get(ROOT/"anchors"/(key.split("_")[1]+".json"))
                    if not(F(scope["lo"])<=l<h<=F(scope["hi"]) and b>=F(scope["b"]) and I>=F(scope["I"])):continue
                    vals=lifted(key,b,l,h,I);d=math.lcm(*(z.denominator for z in vals))
                    raw=np.array([int(z*d) for z in vals],dtype=object)
                elif key.startswith("IP4_"):
                    from product_check import production
                    _,raw,d=production(key,b)
                elif key.startswith(("RCOST_","RC4_")):_,raw,d=generate(key,b,h,I)
                elif key.startswith("FRC4_"):_,raw,d=fractional_root.row(key,b,h,I)
                else:_,raw,d=cw.regenerate(key,b,l,h)
            except ValueError:continue
            base[ident]=(raw[:,None],(F(1),),d)

def run(b,I,tag,points):
    recipes=rl.recipes
    def all_lines(floor):
        out=recipes(floor); out["diluted"]=(-2*floor,F(1,2),-F(1,2),-F(1,2)+2*F(12,491),2*F(443,12275),F(0),F(0));return out
    rl.recipes=all_lines
    slabs.oldfetch_c4=slabs.fetch;cw.imported0=cw.imported
    paths=[]
    import floor_union
    for lb,hb,p,floor in floor_union.gather():
        if p.parent!=ROOT or p.stem.startswith("world"):paths.append((lb,hb,p))
    for pat in ("floor239*","c6*","c5window2397*","c5window240*","c8*","p9*"):
        for p in ROOT.glob(pat+".json"):
            if p.name.count("_")!=2 or not p.name.split("_")[-1][0].isdigit():continue
            rec=read(p)
            if "exact" in rec:paths.append((F(rec["lo"]),F(rec["hi"]),p))
    acc=[];opened=[]
    for l,h in zip(points,points[1:]):
        name=tag+"_"+str(l).replace("/","d")+"_"+str(h).replace("/","d")
        ordered=sorted(paths,key=lambda v:abs(v[0]+v[1]-l-h)+abs(v[1]-v[0]-h+l)/3)
        base={}
        for _,_,p in ordered[:8]:fill(base,p,b,l,h,I)
        for path in ROOT.glob("*_fractional_root.json"):
            if (ROOT/"fractional_root_gate.json").is_file():
                for r in read(path)["rows"]:
                    key=r["family"];_,a,d=fractional_root.row(key,b,h,I);base[(key,)]=(a[:,None],(F(1),),d)
        for v in ("15186.-2694.48075.27117.-20150.-52758.-2694.27117.-52758","2694.4798.38906.37885.-43486.-42845.4798.37885.-42845"):
            for signs in ("-+++-+---","++-+++---"):
                key="RC4_1_MC_"+signs+"_"+v;_,a,d=generate(key,b,h,I);base[(key,)]=(a[:,None],(F(1),),d)
        bank=ROOT.parent/"margin/closure489/residue_RC4_c8_directions.json"
        if bank.is_file():
            for keys in read(bank).values():
                for key in keys:
                    _,a,d=generate(key,b,h,I);base[(key,)]=(a[:,None],(F(1),),d)
        print("active seed",name,len(base),flush=True)
        rec={};old=slabs.store;original=slabs.linprog
        def spy(*args,**kwargs):
            kwargs["options"]=dict(kwargs["options"],time_limit=25)
            ans=original(*args,**kwargs)
            if ans.success:np.savez_compressed(ROOT/(name+"_primal.npz"),primal=ans.x[:410])
            return ans
        slabs.store=lambda n,r:rec.update(r);slabs.linprog=spy
        try:slabs.solve(b,l,h,base)
        finally:slabs.store=old;slabs.linprog=original
        if "exact" in rec:
            rec["minimum_cut_cost"]=str(I);put(ROOT/(name+".json"),rec);acc.append([name,str(l),str(h),str(rec["exact"])])
        else:opened.append([name,str(l),str(h),rec.get("best")])
        left=[[str(x),str(y)] for x,y in zip(points,points[1:]) if x>=h]
        put(ROOT/(tag+"_partition.json"),dict(b=b,minimum_cut_cost=I,accepted=acc,open=opened,left=left))
if __name__=="__main__":run(F(sys.argv[1]),F(sys.argv[2]),sys.argv[3],list(map(F,sys.argv[4:])))
