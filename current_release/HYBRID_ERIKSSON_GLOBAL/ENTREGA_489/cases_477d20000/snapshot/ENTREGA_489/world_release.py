"""Audit mixed-threshold slabs and freeze an exact chain for all physical densities."""
import os
for opt in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","MKL_NUM_THREADS"):os.environ[opt]="3"
from pathlib import Path
from fractions import Fraction as F
import sys,math,json,hashlib
from freeze_c4 import save,sha,read,D,H
sys.path.insert(0,str(H/"c2_marked"))
import floor_union as fu
C,P=fu.C,fu.P
GLOBAL=F(198749,5000000);CENTRAL=F(319,8000);LOWER=F(239,10000)

def band_evidence(s,l,h,I):
    domain=H/"c2_physical/next/cheap_improve/density_band"
    records=[]
    for path in domain.glob("*bound_*.json"):
        r=read(path)
        if not {"T","rho","cut","first","second"}<=r.keys():continue
        x,y=map(F,r["rho"]);low,high=map(F,r["cut"])
        if F(r["T"])<=s and x<=l<h<=y:records.append((low,high,path))
    used=[];reached=F(0)
    for low,high,path in sorted(records):
        if low<=reached<high:
            reached=high;used.append(path)
            if I<=reached:return used
    return []

def legal_floor(s,l,h,I):
    if s>=LOWER and (I<=GLOBAL or (I<=F(997,25000) and h<=F(3197,10000)) or (I<=F(1,25) and h<=F(151,500))):return True
    if s>=F(19,800) and (I<=F(196871,5000000) or (I<=F(3947,100000) and h<=F(3197,10000))):return True
    if band_evidence(s,l,h,I):return True
    for z in read(P/"intermediate_floors.json"):
        t=F(z["B"]);module="FloorPrice"+str(t.numerator)+"D"+str(t.denominator)
        if s>=t and I<=F(z["floor"]) and (P/(module+".olean")).is_file():
            lines=(P/(module+".log")).read_text("utf8")
            return "error" not in lines and "sorryAx" not in lines and "[propext, Classical.choice, Quot.sound]" in lines
    return False

def candidates(target):
    assert F(1,50)<target<F(3,125)
    paths={p:floor for l,h,p,floor in fu.gather()} if target>=LOWER else {}
    for part in [*C.glob("c8*_partition.json"),*C.glob("p9*_partition.json")]:
        rec=read(part)
        if F(rec["b"])>target:continue
        for name,l,h,m in rec["accepted"]:paths[C/(name+".json")]=True
    rows=[]
    for p,floor in paths.items():
        rec=read(p);s,l,h=map(F,(rec["b"],rec["lo"],rec["hi"]))
        assert s<=target and 8*s<=l<h<=F(1,2)
        I=F(rec["minimum_cut_cost"]) if floor else None
        if floor:
            assert legal_floor(s,l,h,I),(s,l,h,I)
        rows.append((l,h,p,I))
    return rows

def select(rs,b):
    frontier=8*b;chain=[];holes=[]
    while frontier<F(1,2):
        options=[r for r in rs if r[0]<=frontier<r[1]]
        if options:
            best=max(options,key=lambda r:(r[1],-F(read(r[2])["b"]),r[2].name));chain.append(best);frontier=best[1]
        else:
            right=min([r[0] for r in rs if r[0]>frontier]+[F(1,2)]);holes.append((frontier,right));frontier=right
    return chain,holes

def audit(b,freeze=False):
    key=str(b).replace("/","d");chain,holes=select(candidates(b),b);bins=[]
    for lo,hi,p,I in chain:
        v=read(p);aud=P/("external_counter_audit_"+p.name)
        if not aud.is_file() or read(aud)["dual_sha"]!=sha(p):
            if I is None:fu.verify_one(p,True)
            else:fu.enhanced(p,I)
        w=read(aud);arr=list(map(F,v["columns"]))
        assert w["differences"]==0 and sha(p)==w["dual_sha"] and w["columns"]==v["columns"] and len(arr)==410
        assert F(w["certified_max"])==F(v["exact"])==max(arr)<0
        assert all(not label[0].startswith("OB4_") for label,mu in v["active_rows"])
        bins.append(dict(lo=str(lo),hi=str(hi),source_b=v["b"],floor=str(I) if I else None,maximum=v["exact"],terms=len(v["active_rows"]),proof=p.relative_to(H).as_posix(),replay=aud.relative_to(H).as_posix(),dual_sha=sha(p),replay_sha=sha(aud)))
        print("checked",p.stem,flush=True)
    record=dict(target=str(b),density_required=[str(8*b),"1/2"],bins=bins,holes=[[str(x),str(y)] for x,y in holes],comparisons=len(bins)*410)
    (C/("world_verified_"+key+".json")).write_text(json.dumps(record,indent=2),"utf8")
    print("holes",holes,"comparisons",record["comparisons"],flush=True)
    if holes or not freeze:return
    dest=D/("world_"+key);dest.mkdir(exist_ok=True);files={};modules=[]
    for idx,rec in enumerate(bins):
        for k in ("proof","replay"):
            original=H/rec[k];out=dest/original.name;save(out,original.read_bytes());files[out.name]=sha(out)
        vals=list(map(F,read(H/rec["proof"])["columns"]));den=math.lcm(*(x.denominator for x in vals));ints=[int(x*den) for x in vals]
        mod="World"+key.replace("d","D")+"B"+str(idx)
        st=(D/"Columns489.lean").read_text("utf8").replace("HybridBand489",mod)
        modtext=st[:st.index("def columns")]+"def columns : List Int := ["+",\n".join(map(str,ints))+"]\ndef denominator : Nat := "+str(den)+"\ndef worst : Int := "+str(max(ints))+"\n"+st[st.index("theorem number_of_types"):]
        q=D/(mod+".lean");save(q,modtext.encode());files["../"+q.name]=sha(q);modules.append(mod)
    deps=["margin/closure489/uniform_floor_FREEZE.json","margin/closure489/Floor2390.lean","margin/closure489/ResidueImproved.lean","c2_marked/FractionalRootedSquare.lean","c2_marked/RootedCutSquare.lean","c2_global/finite_lift/kernel_manifest.json","c4_master/fractional_root_gate.json","c2_marked/local_gram_independent.json","c2_marked/verify_slab.py","c2_marked/verify_c4_slab.py","c2_marked/verify_floor.py","c2_marked/rooted_cut_verify.py","c2_marked/fractional_root_check.py","c2_physical/next/fractional/verified_columns.py"]
    if any(v["floor"]==str(CENTRAL) for v in bins):
        deps.extend(["c2_physical/next/cheap_improve/density_239d10000_319d8000_3197d10000.json","c2_physical/next/cheap_improve/recheck_239d10000_319d8000_3197d10000.json"])
    if any(v["floor"] and F(v["floor"])>CENTRAL for v in bins):
        deps.extend(["c2_physical/next/cheap_improve/density_239d10000_319d8000_3197d10000.json","c2_physical/next/cheap_improve/recheck_239d10000_319d8000_3197d10000.json","c2_physical/next/cheap_improve/paired_239d10000_997d25000_3197d10000_319d8000.json","c2_physical/next/cheap_improve/paired_239d10000_1d25_3d10_0.json","c2_physical/next/cheap_improve/paired_239d10000_1d25_151d500_997d25000.json","c2_physical/next/cheap_improve/DENSITY_PROOFS.md"])
    if any(any(k[0].startswith("IP4_") for k,w in read(H/v["proof"])["active_rows"]) for v in bins):
        deps.extend(["c2_marked/product_check.py","c2_marked/ParametricSignature.lean","c2_marked/IndependentRootProduct.lean","c4_master/product_gate.json"])
    seals={k[0].split("_")[1] for v in bins for k,w in read(H/v["proof"])["active_rows"] if k[0].startswith("LIFT4_")}
    for seal in sorted(seals):
        manifest=C/"anchors"/(seal+".json");assert sha(manifest)==seal
        q=read(manifest);deps.append(manifest.relative_to(H).as_posix())
        for side in ("negative","positive"):
            deps.extend(["c4_master/anchors/"+q[side]["source"],"c2_marked/"+q[side]["counter"]])
    if seals:deps.extend(["c2_marked/range_four_check.py","c2_marked/DensityLocalizer.lean"])
    if b<LOWER:
        deps.extend(["margin/closure489/Floor2375.lean","c2_physical/next/cheap_improve/paired_19d800_3947d100000_3197d10000_0.json","c2_marked/intermediate_floors.json"])
        for z in read(P/"intermediate_floors.json"):
            t=F(z["B"]);module="c2_marked/FloorPrice"+str(t.numerator)+"D"+str(t.denominator)
            if any(v["floor"] and F(v["floor"])==F(z["floor"]) for v in bins):deps.extend([module+".lean",module+".log"])
        for r in bins:
            if not r["floor"]:continue
            for receipt in band_evidence(F(r["source_b"]),F(r["lo"]),F(r["hi"]),F(r["floor"])):
                deps.append(receipt.relative_to(H).as_posix())
                for name,expected in read(receipt).get("sha256",{}).items():
                    scripts=[path for path in receipt.parent.parent.rglob(name) if sha(path)==expected]
                    assert scripts,(receipt,name,expected)
                    deps.append(scripts[0].relative_to(H).as_posix())
    record.update(conclusion="strict for finite simple triangle-free graphs with normalized nonnegative real weights",lean_modules=modules,full_graph_to_table_lean="open",dependencies={x:sha(H/x) for x in deps},files=files)
    p=dest/"FREEZE.json";save(p,json.dumps(record,indent=2).encode());print("freeze",sha(p),flush=True)
if __name__=="__main__":audit(F(sys.argv[1]),"--freeze" in sys.argv[2:])
