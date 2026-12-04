"""Show the elaborated Lean types alongside each numbered bilingual theorem."""
from pathlib import Path
import json
import re
import sys
import shutil
from hashlib import sha256
import forest_native_run as driver
from assemble import DOCS
from census import OUT, SP, read, sha

DESK=OUT/"build/printed-theorem-types"
MAIN={
 "t:forest":"Main_ForestArchiveEntire/universal,nominal",
 "t:floor":"Main_Core/maximizer_degree_floor,crossing_floor",
 "t:clip":"Main_RegionalClip/regional R4_SphereContinuity/bclnv_spherical_bound,ccz_spherical_bound",
 "t:shore":"Main_Recombination/shore_bound",
 "t:policy":"R2_Greedy/greedy_fails R2_Barriers/martingale_fails Main_PolicyCorrectedWalk/certificate_oriented_cost Main_PolicyTreeUniversal/all_tree_means",
 "t:sphere":"Main_CycleBarrier/unbounded Main_Hyperplane/additive_window",
 "p:progress":"Main_ColoredPhysicalClosure/beta_below_original_leaf Main_ColoredWedgeSource/SparseHalfSuite.ColoredCuts.FlagEncoder.EarlierCutBounds.lowCut,SparseHalfSuite.ColoredCuts.FlagEncoder.EarlierCutBounds.outsideMass,SparseHalfSuite.ColoredCuts.FlagEncoder.EarlierCutBounds.upperMass,SparseHalfSuite.ColoredCuts.FlagEncoder.EarlierCutBounds.lowDensity,SparseHalfSuite.ColoredCuts.FlagEncoder.EarlierCutBounds.affine,SparseHalfSuite.ColoredCuts.FlagEncoder.EarlierCutBounds.wedge",
 "t:transfer":"R4_SphereContinuity/R4Sphere.sphereFromUnweighted,bclnv_spherical_bound,ccz_spherical_bound Main_SphericalExactExamples/higman_sims_exact",
 "t:cutwindow":"R4_WeightedCut/windowFromBCL",
 "t:newresults":"Main_BipartiteGramRank/three_coordinates R3_MomentRegime/momentRegime R4_BipartiteGram/bipartiteGram R4_H1Barrier/walk000,walk111 R4_IterBarrier/walk00,walk13 Main_PolicyHybridWalk/hybrid_cost Main_PolicySignedMinima/single_corrected_minimum,single_raw_minimum,double_corrected_minimum,double_raw_minimum",
 "l:continuity":"HalfStability/beta_lipschitz HalfExtremes/first_order_half,extreme_optimum Main_OptimalFace/optimal_half_convex_hull",
 "p:laws":"Main_WitnessSiteComplete/three_frontier_laws",
 "l:repair":"Main_OddRepair/physical_repair",
 "c:two":"Main_Recombination/two_regimes",
 "p:coarea":"Main_Coarea/signless_coarea Main_LayerIntegral/weighted_integral,edge_inequality",
 "p:perturb":"R4_RepairedCheck/repaired R4_RepairedBarrier/barrier Main_RepairedPhysicalConclusion/least_mode_obstruction,physical_obstruction Main_WindowControlsPaired/same_edges_different_weights,distinct_budgets,changed_physical",
 "p:median":"Main_MedianExistence/exists_median Main_Complement/complementary_price,cheaper_orientation,variation Main_FaceVariance/exact_direction",
 "p:unoriented":"Main_BipartiteLaw/centered_floor",
 "p:lobe":"R4_H1Barrier/walk000,walk001,walk010,walk011,walk100,walk101,walk110,walk111 R4_IterBarrier/walk00,walk01,walk02,walk03,walk10,walk11,walk12,walk13 Main_PolicyDecoyFamily/separated_terminal_costs Main_PolicySignedMinima/single_corrected_minimum,single_raw_minimum,double_corrected_minimum,double_raw_minimum",
 "p:sdp":"Main_SphericalHalf/floor Main_SphericalExactExamples/clebsch_exact,higman_sims_exact",
 "p:bipcenter":"R4_BipartiteGram/bipartiteGram,reassemble Main_BipartiteGramRank/three_coordinates",
 "p:cubicarc":"R3_MomentRegime/momentRegime Main_AngularMoment/cubic_window",
}
MAPS={"main":MAIN,"cayley":{
 "c:four":"Cayley_Theorem/cayley_four,cayley_published",
 "c:sign":"Cayley_Bisection/bisection,equitable",
 "c:mono":"Cayley_InducedBasis/monomial_basis Cayley_Monomial/monomial_vector",
 "c:galois":"Cayley_RationalCriterion/rational_criterion",
 "c:octave":"Cayley_LeastCharacter/eighth_central Cayley_OctagonConjugate/octagonal_shores Model_Wagner/exact_half",
 "c:fibres":"Inertia_Fibres/cayley_pullback Cayley_RationalCriterion/rational_criterion Cayley_Column/signless_corollary",
},"rigidity":{
 "r:equality":"Rigidity_GraphonRepresentatives/unit_interval_equality_ae Rigidity_KernelModels/balanced_pentagon,balanced_petersen",
 "r:pairs":"Rigidity_KernelPairBounds/exterior_pair_bound Rigidity_FourCells/pair_mass_bound",
 "r:scalar":"Rigidity_Scalar/scalar,balance_pair",
 "r:window":"Rigidity_GraphonSameWindow/same_independence_window",
 "r:defects":"Rigidity_Quotient/quotient_parameters Rigidity_ClebschDefects/finite_clebsch",
 "r:kernel":"Rigidity_KernelQuotient/zero_defect_quotient Rigidity_KernelDefectWindow/compact_defect_window,small_clebsch_defect",
},"inertia":{
 "i:inertia":"Inertia_Theorem/connected_model,physical_bound",
 "i:schur":"Inertia_Schur/psd_difference,equal_contacts",
 "i:balance":"Inertia_Balance/balance,ordinary_degree",
 "i:path":"Inertia_InducedPath/connected_classification Inertia_PairedShore/remaining_contains_path",
 "i:width":"Inertia_Width/treewidth_five",
}}
AUX={"sec:spectral":"Main_WindowControlsComplete/fixed_control_census Main_WindowControlsFixedOptimum/fixed_exact",
     "sec:sdp":"Main_CensusBatches/census_maximum,bank_physical,bank_population Main_CenteredCensusBook/bank_strict,bank_degree_band,enlarged_maximum",
     "app:bank":"Main_ControlExtremaBookOrdinary/fixed_costs Main_ControlExtremaHundreds/wagner_hundred,higman_sims_hundred Main_ControlIntervalsComplete/eight_physical_intervals",
     "sec:trace-regions":"Main_RegionalUnconditional/exclusion_from_regional_tests Main_RegionalExclusions/sufficient_budgets",
     "sec:density-purchases":"Main_DensityWindowComplete/density_thirteen_fiftieths,density_seven_twenty_fifths",
     "sec:cheap-three-eightieths":"Main_HistoricalCheapComplete/cut_three_eightieths",
     "sec:heavy-fibre":"Main_HistoricalAtomFibre/heavy_atom,heavy_fibre",
     "sec:vega-degree":"Main_VegaDegreeCriterion/minimum_degree_sparse"}
ALLOWED={"propext","Classical.choice","Quot.sound","Lean.ofReduceBool"}

def translate(spec):
    declarations={}
    files={}
    for token in spec.split():
        name,fields=token.split("/")
        local=OUT/"lean_suite"/(name+".lean")
        obj=local.with_suffix(".olean")
        log=local.parent/"receipts"/(name+".json")
        if not local.is_file():
            local=SP/"lean"/(name+".lean")
            obj=local.with_suffix(".olean")
            log=local.with_suffix(".receipt.json")
        raw=read(log)
        assert sha(local)==raw["source"] and sha(obj)==raw["olean"] and "4.21.0," in raw["version"]
        names=re.findall(r"'([\w.]+)' (?:does not depend on any axioms|depends on axioms:)",raw["output"])
        for f in fields.split(","):
            if "." in f:decl=f
            else:
                candidates=[n for n in names if n.rsplit(".",1)[-1]==f]
                assert len(candidates)==1,(name,f,candidates)
                decl=candidates[0]
            declarations[decl]=name
        files[name]={"source":sha(local),"object":sha(obj),"receipt":sha(log)}
    return declarations,files

def render(specs):
    modules={}
    owners={}
    grouped={}
    for k,spec in specs.items():
        decs,files=translate(spec)
        grouped[k]=sorted(decs)
        modules.update(files)
        owners.update(decs)
    return modules,owners,grouped

def query(modules,owners):
    lines=["import "+m for m in sorted(modules)]+["set_option pp.fullNames true","set_option pp.universes false"]
    for q in sorted(owners):
        lines.extend([f'#eval IO.println "TYPE {q}"',f'#check @{q}',f'#print axioms {q}'])
    return "\n".join(lines)+"\n"

def edition(doc,lang):
    name=f"{doc}_{lang}"
    path=OUT/DOCS[doc]/lang/(name+".tex")
    tex=path.read_text("utf8")
    aux=path.with_suffix(".aux").read_text("utf8")
    labels={k:(n,int(p)) for k,n,p in re.findall(r"\\newlabel\{([^}]+)\}\{\{([^}]*)\}\{(\d+)\}",aux)}
    blocks={}
    for m in re.finditer(r"\\begin\{(theorem|lemma|cor|corollary|prop|proposition)\}(.*?)\\end\{\1\}",tex,re.S):
        key=re.search(r"\\label\{([^}]+)\}",m[2])[1]
        assert key not in blocks
        blocks[key]=dict(number=labels[key][0],page=labels[key][1],text=m[0],source_line=tex.count("\n",0,m.start())+1)
    if doc=="main":
        for key in AUX:
            token=r"\label{"+key+"}"
            a=tex.index(token)
            start=list(re.finditer(r"(?m)^\\(section|subsection)\*?\{",tex[:a]))[-1]
            level=r"section" if start[1]=="section" else r"(?:section|subsection)"
            end=re.search(r"(?m)^\\(?:"+level+r"\*?\{|appendix\b|bibliographystyle\b)",tex[a+len(token):])
            assert end is not None,key
            blocks[key]=dict(section=labels[key][0],page=labels[key][1],heading=tex[start.start():a].strip(),
                text=tex[start.start():a+len(token)+end.start()].strip(),source_line=tex.count("\n",0,a)+1)
    return blocks

def audit(doc,build=False,partial=False):
    specs=dict(MAPS[doc])
    if doc=="main":specs.update(AUX)
    en,es=(edition(doc,l) for l in ("en","es"))
    assert set(en)==set(es)
    if partial:
        assert set(specs)<=set(en)
    else:
        assert set(specs)==set(en),(doc,set(en)^set(specs))
    mods,owners,grouped=render(specs)
    if doc=="main":
        buckets={}
        for decl,mod in owners.items():
            bucket=sha256(mod.encode()).hexdigest()[0]
            buckets.setdefault(bucket,[]).append(decl)
        jobs={}
        for key,items in sorted(buckets.items()):
            ordered=sorted(items,key=lambda q:(owners[q],q))
            for i in range(0,len(ordered),9):
                jobs[doc+"Types_"+key+str(i//9)]=ordered[i:i+9]
    else:
        jobs={doc+"Types":list(owners)}
    records={}
    types={}
    for job,batch in jobs.items():
        subset={q:owners[q] for q in batch}
        dependencies={mod:mods[mod] for mod in sorted(set(subset.values()))}
        logs,rows=checked_batch(job,dependencies,subset,build)
        assert not types.keys() & rows.keys()
        records[job]=logs
        types.update(rows)
    assert set(types)==set(owners),(doc,set(types)^set(owners))
    return dict(paper=doc,modules=mods,raw_jobs=records,declarations=types,
                statements={k:{"en":en[k],"es":es[k],"declarations":v} for k,v in grouped.items()})

def checked_batch(job,mods,owners,build):
    code=query(mods,owners)
    src=DESK/(job+".lean")
    record=DESK/(job+".log.json")
    side=DESK/(job+".inputs.json")
    if build:
        DESK.mkdir(exist_ok=True)
        if not src.is_file() or src.read_text("utf8")!=code or not record.is_file() or not side.is_file() or read(side)!=mods or read(record)["returncode"]!=0:
            src.write_bytes(code.encode())
            shutil.copyfile(OUT/"build/joint-native/lean_native.sh",DESK/"lean_native.sh")
            driver.OUT=DESK
            run=driver.run(job,[src.name],59)
            assert run["returncode"]==0 and run["seconds"]<60,job
            side.write_text(json.dumps(mods,indent=2)+"\n","utf8")
    assert src.read_bytes()==code.encode() and read(side)==mods
    r=read(record)
    assert r["returncode"]==0 and r["threads"]==1 and r["seconds"]<60 and r["source_sha256"]==sha(src)
    types={}
    for dec,body in re.findall(r"^TYPE ([\w.]+)\n(.*?)(?=^TYPE |\Z)",r["output"],re.M|re.S):
        assert dec not in types and dec in owners
        sig,ax=body.split("'"+dec+"' ",1)
        if ax.startswith("does not depend"):trust=[]
        else:
            assert re.fullmatch(r"depends on axioms:\s*\[([^\]]*)\]\s*",ax),(job,dec,ax)
            trust=sorted(t.strip() for t in ax[ax.index("[")+1:ax.index("]")].split(","))
        assert set(trust)<=ALLOWED and sig.strip(),dec
        types[dec]={"module":owners[dec],"kernel_type":sig.strip(),"axioms":trust}
    assert set(types)==set(owners),(job,set(types)^set(owners))
    return {"source":sha(src),"compiled_log":sha(record),"imports":sha(side)},types

if __name__=="__main__":
    names=[s for s in sys.argv[1:] if s in DOCS] or list(DOCS)
    partial="--partial" in sys.argv
    outputs={d:audit(d,"--build" in sys.argv,partial) for d in names}
    if set(names)==set(DOCS) and not partial:
        (OUT/"build/printed-theorem-types.json").write_text(json.dumps(outputs,ensure_ascii=False,indent=2)+"\n","utf8")
    print(sum(len(v["statements"]) for v in outputs.values()),"statement records",sum(len(v["declarations"]) for v in outputs.values()),"type records")
