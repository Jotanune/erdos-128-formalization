"""Audit an exhaustive world-density cover allowing an interval to use both sides of one four-type split."""
import os
for opt in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","MKL_NUM_THREADS"):os.environ[opt]="3"
from pathlib import Path
import math,sys,hashlib,json
import world_release as w
from world_release import F,H,D,C,P,read,sha,save
from range_four_check import lifted
from scalar_branch import name as branch_label
from branch_markers import quote as marked_price
R=C/"branch4"

def candidate_pool(b):
    pool=[(l,h,p,I,None,F(read(p)["b"])) for l,h,p,I in w.candidates(b)]
    for p in R.glob("*_replay.json"):
        rec=read(p);s,l,h,I=map(F,[rec[key] for key in ("b","lo","hi","I")])
        if s>b or not rec["exhaustive"]:continue
        assert set(rec["branches"])=={"hi","lo"} and w.legal_floor(s,l,h,I)
        pool.append((l,h,p,I,rec,s))
    return pool

def pick(b):
    pool=candidate_pool(b);left=8*b;cover=[];gaps=[]
    while left<F(1,2):
        options=[r for r in pool if r[0]<=left<r[1]]
        if options:
            best=max(options,key=lambda r:(r[1],r[4] is None,-r[-1],r[2].name));cover.append(best);left=best[1]
        else:
            right=min([r[0] for r in pool if left<r[0]]+[F(1,2)]);gaps.append([left,right]);left=right
    return cover,gaps

def inspect(b,freeze=False):
    key=str(b).replace("/","d");bins,gaps=pick(b);print("preview",len(bins),gaps,flush=True)
    records=[];modules=[];files=set();programs=0;deps=set()
    # Existing verified kernels and physical proofs are shared across the neighboring releases.
    prior=D/"world_191d8000/FREEZE.json";deps.add(prior)
    for n,hsh in read(prior)["dependencies"].items():
        p=H/n
        if p.is_file() and sha(p)==hsh:deps.add(p)
        else:deps.add(prior.parent/"dependencies"/n)
    for n in ("world_case_release.py","world_release.py","ERIKSSON_MIT_LICENSE","Columns489.lean"):deps.add(D/n)
    for n in ("scalar_branch.py","MixedFour.lean","FourCaseElimination.lean","SCALAR_BRANCH.md","floor_union.py","independent_products.py","product_check.py"):deps.add(P/n)
    datafiles=[]
    for idx,(l,h,p,I,branch,s) in enumerate(bins):
        if I is not None:
            assert w.legal_floor(s,l,h,I)
            if I>F(1,25):deps.add(H/"c2_physical/next/cheap_improve/density_band/ADMISSIBLE_CUT_RANGE.md")
            for fp in w.band_evidence(s,l,h,I):
                deps.add(fp)
                for n,hsh in read(fp).get("sha256",{}).items():
                    candidates=[q for q in fp.parent.parent.rglob(n) if sha(q)==hsh]
                    assert candidates,(fp,n);deps.add(candidates[0])
            for z in read(P/"intermediate_floors.json"):
                t=F(z["B"]);mod="FloorPrice"+str(t.numerator)+"D"+str(t.denominator)
                if I==F(z["floor"]):deps.update([P/(mod+".lean"),P/(mod+".log")])
        branches=[]
        if branch:
            deps.add(p);mask=branch["mask"];pivot=F(branch["pivot"])
            assert 0<mask<127 and 0<pivot<1
            cases=[(side,R/a["file"],P/a["audit"],a) for side,a in sorted(branch["branches"].items())]
        else:
            mask=pivot=None;cases=[("all",p,P/("external_counter_audit_"+p.name),None)]
        for side,source,replay,a in cases:
            v=read(source);assert [F(v[k]) for k in ("b","lo","hi")]==[s,l,h]
            if I is not None:assert F(v["minimum_cut_cost"])==I
            labels=[k[0] for k,wt in v["active_rows"]];assert all(F(wt)>0 for k,wt in v["active_rows"])
            assert all(not k.startswith("OB4_") for k in labels)
            conditional={k for k in labels if k.startswith(("B4S_","BR4_"))}
            if branch:
                assert a["sha"]==sha(source) and a["audit_sha"]==sha(replay)
                for k in conditional:
                    if k.startswith("BR4_"):
                        marked_price(k,s,l,h,I,mask,pivot,side,True)
                        deps.update([P/"branch_markers.py",P/"branch_pipeline.py",P/"four_cut_product.py",P/"quartet_rows.py"])
                    else:assert k in {branch_label(mask,pivot,side,j) for j in range(7)}
            else:
                assert not conditional
                if not replay.exists() or read(replay)["dual_sha"]!=sha(source):
                    if I is None:w.fu.verify_one(source,True)
                    else:w.fu.enhanced(source,I)
            for lab in labels:
                if lab.startswith("HQ4_"):
                    deps.update([P/"density_quartic.py",P/"DensityQuartic.lean",P/"DENSITY_QUARTIC.md",C/"quartic_physical.json"])
                if lab.startswith("S4P_") or lab.startswith("BR4_") and "_budget" in lab:
                    external=H/"margin/closure489"
                    deps.update([P/"quartet_rows.py",external/"s4p_rows.py",external/"s4p_verify.py",external/"S4PQuartets.lean",external/"s4p_acceptance.json"])
                if lab.startswith("MCT_"):
                    deps.update([P/"mass_cut.py",P/"mass_cut_gate.py",C/"mass_cut_gate.json",P/"InteriorMassCut.lean",P/"InteriorMassCut.log",P/"MASS_CUT.md"])
                if lab.startswith("FRC6_"):
                    external=H/"margin/closure489"
                    deps.update([P/"six_quota.py",external/"frc6_rows.py",external/"frc6_prove.py",external/"frc6_binary_minima.json",external/"frc6_portfolio.json"])
                    manifest=external/"frc6_verified.json"
                    assert sha(manifest)=="d918c426699da4afbd6a343b73ee6386fbf64310fcd565fd6f15d8cf63dbd189"
                    deps.update([manifest,external/"frc6_controls.json",external/"FractionalSixLift.lean",external/"FractionalSixLift.log",external/"FractionalSix.lean",external/"FRC6.md",external/"frc6_BCL_comparison.json"])
                if lab.startswith("LIFT4_"):
                    lifted(lab,s,l,h,I);ap=C/"anchors"/(lab[6:]+".json");scope=read(ap);deps.add(ap)
                    for a0 in ("negative","positive"):deps.update([ap.parent/scope[a0]["source"],P/scope[a0]["counter"]])
                    deps.update([P/"range_four_check.py",P/"BootstrapFour.lean"])
            rr=read(replay);cols=list(map(F,v["columns"]))
            assert rr["dual_sha"]==sha(source) and rr["differences"]==0 and rr["columns"]==v["columns"] and len(cols)==410 and max(cols)==F(rr["certified_max"])==F(v["exact"])<0
            mod="CaseWorld"+key.replace("d","D")+"B"+str(idx)+side.capitalize()
            branches.append(dict(side=side,proof=source.relative_to(H).as_posix(),replay=replay.relative_to(H).as_posix(),terms=len(labels),maximum=v["exact"],module=mod))
            datafiles.append((source,replay,mod,cols));programs+=1
        records.append(dict(lo=str(l),hi=str(h),s=str(s),I=str(I) if I else None,mask=mask,pivot=str(pivot) if pivot else None,programs=branches))
        print("checked",str(l),str(h),len(branches),flush=True)
    record=dict(b=str(b),covered=records,gaps=[list(map(str,g)) for g in gaps],intervals=len(records),programs=programs,prices=410*programs,full_lean=False)
    (C/("cases_verified_"+key+".json")).write_text(json.dumps(record,indent=2),"utf8")
    print("verified",len(records),programs,"gaps",gaps,flush=True)
    if gaps or not freeze:return
    dest=D/("cases_"+key)
    if (dest/"FREEZE.json").exists():raise FileExistsError("already frozen")
    dest.mkdir(exist_ok=True)
    header=(D/"Columns489.lean").read_text("utf8")
    for source,replay,mod,cols in datafiles:
        files.update([source,replay]);den=math.lcm(*(z.denominator for z in cols));nums=[int(z*den) for z in cols]
        pref=header.replace("HybridBand489",mod)
        body=pref[:pref.index("def columns")]+"def columns : List Int := ["+",\n".join(map(str,nums))+"]\ndef denominator : Nat := "+str(den)+"\ndef worst : Int := "+str(max(nums))+"\n"+pref[pref.index("theorem number_of_types"):]
        path=D/(mod+".lean");save(path,body.encode());files.add(path);modules.append(mod)
    hashes={}
    for path in sorted(files|deps):
        rel=path.relative_to(H).as_posix();out=dest/"snapshot"/rel;out.parent.mkdir(parents=True,exist_ok=True)
        save(out,path.read_bytes());hashes[rel]=sha(out)
    record.update(conclusion="strict on all finite triangle-free simple graphs with normalized nonnegative real weights",hashes=hashes,lean_modules=modules)
    save(dest/"FREEZE.json",json.dumps(record,indent=2).encode());print("freeze",sha(dest/"FREEZE.json"),flush=True)
if __name__=="__main__":
    b=F(sys.argv[1])
    if "--preview" in sys.argv:
        rows,gaps=pick(b);print("candidates",len(rows),sum(r[4] is not None for r in rows),"gaps",gaps)
    else:inspect(b,"--freeze" in sys.argv[2:])
