"""Cross-read the public claims and the archived #check output without rebuilding certificates."""
import hashlib
import json
import os
import re
from fractions import Fraction as F
from pathlib import Path
for var in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","MKL_NUM_THREADS"):os.environ[var]="1"

ROOT=Path(__file__).resolve().parents[1]
P=ROOT/"build/printed-theorem-types"
SP=ROOT.parent/"agent_spectral_martingale/lean"
PAPERS={"main":"main_paper","cayley":"companions/companion_01_cayley",
        "rigidity":"companions/companion_02_rigidity","inertia":"companions/companion_03_inertia_structure"}
def sha(b):return hashlib.sha256(b).hexdigest()
def digest(p):return sha(p.read_bytes())
def norm(s):return re.sub(r"\s+","",s)
def require(t,k):
    if not t:raise ValueError(k)
def relative(p):
    try:return p.relative_to(ROOT).as_posix()
    except ValueError:return "../"+p.relative_to(ROOT.parent).as_posix()
def loc(p,s,body):
    return {"path":relative(p),"line":1+s.count("\n",0,s.index(body)),"text_sha256":sha(body.encode()),
            "file_sha256":digest(p)}
def declarations():
    found={}
    index=P.parent/"printed-theorem-types.json"
    if index.is_file():
        snapshot=json.loads(index.read_bytes())
        jobs={n:h for paper in snapshot.values() for n,h in paper["raw_jobs"].items()}
        paths=[P/(n+".log.json") for n in sorted(jobs)]
        for p in paths:require(digest(p)==jobs[p.name.removesuffix(".log.json")]["compiled_log"],p.name)
    else:
        paths=sorted(P.glob("mainTypes_*.log.json"))+[P/(s+"Types.log.json") for s in ("cayley","rigidity","inertia")]
    for p in paths:
        r=json.loads(p.read_bytes());src=P/(r["name"]+".lean"); inputs=P/(r["name"]+".inputs.json")
        require(r["source_sha256"]==digest(src) and r["returncode"]==0 and r["threads"]==1 and
                0<r["seconds"]<60,r["name"])
        for b in re.split(r"(?m)^TYPE ",r["output"])[1:]:
            name=b.splitlines()[0];typ=b[len(name):].split("'"+name+"'")[0].strip()
            require("#check @"+name in src.read_text("utf8"),name)
            require(name not in found or found[name]["type"]==typ,"duplicate type")
            found[name]=dict(type=typ,path=relative(p),sha256=digest(p),inputs_sha256=digest(inputs),
                source_sha256=r["source_sha256"])
    return found
def pick(types,end,snips=()):
    matches=[(k,v) for k,v in types.items() if k.endswith("."+end)]
    require(len(matches)==1,end)
    k,v=matches[0]
    for s in snips:require(norm(s) in norm(v["type"]),k+" "+s)
    return dict(name=k,**v)

def check():
    types=declarations(); docs={}; cards={}
    for key,sub in PAPERS.items():
        docs[key]={}
        for lang in ("en","es"):
            p=ROOT/sub/lang/(key+"_"+lang+".tex");docs[key][lang]=(p,p.read_text("utf8"))
    def card(label,paper,decls,scope,terms=()):
        d={}
        for lang,(p,s) in docs[paper].items():
            m=re.search(r"\\begin\{(theorem|prop|cor|lemma)\}\\label\{"+re.escape(label)+r"\}.*?\\end\{\1\}",s,re.S)
            require(m,label+" "+lang);d[lang]=loc(p,s,m.group())
            for f in terms:require(norm(f) in norm(m.group()),label+" "+lang+" "+f)
        cards[label]=dict(public=d,scope=scope,formal=[pick(types,k,t) for k,t in decls])
    card("t:forest","main",[("Entire.universal",("LargeCut (2 / 47)","Set.Iio (2486 / 10000)","Set.Ioi (3197 / 10000)","1 / 25","< 49 / 2000 - 1 / 2 ^ 7000000")),("Entire.nominal",("< 49 / 2000",))],
         "All finite triangle-free simple graphs, nonnegative normalized real weights. BCL general maximum cut and both low/high unweighted density clauses are explicit inputs. Both endpoints are inside the closed physical cover.",["49/2000-2^{-7000000}"])
    card("t:floor","main",[("maximizer_degree_floor",("capacities p →","0 < w v","4 * SparseHalfSuite.beta A w ≤"))],
         "Only positive sites of a maximizer on one fixed graph; its degree floor is not asserted throughout arbitrary capacities.",["4M"])
    card("t:clip","main",[("OddRepair.regional",("3197 / 10000","= 1","1 / 20","1 / 50","15 / 94","7 / 50","20291 / 846000","2133 / 98000"))],
         "Weighted unit least signless mode; density, clipped mean and degree-weighted defect bounded. Published signless input and stronger preprint are alternative hypotheses.",["20291/846000","2133/98000"])
    card("t:shore","main",[("shore_bound",("B ⊆ S","0 < s","s / 2 ≤ b","s < 1 →","s / (2 * b)"))],
         "The residual optimum is normalized only for nonzero residual mass. Crossing and internal terms are measured in original weights.",["(1-s)^2T_R","k^2e(B)"])
    card("t:policy","main",[("greedy_fails",("25381 1240020",)),("martingale_fails",("expectationFails",)),("all_tree_means",("TreeWith","≤ M"))],
         "Existential failures on weighted examples. Concrete real-policy and complete-tree endpoints are separately indexed below; these do not give lower bounds on beta.",["1/50"])
    card("t:sphere","main",[("Cycle.unbounded",("∀ (K : ℝ)","2 ≤ k","0 < R4Sphere.sphereValue","∀ (s : Finset")),("SignLaw.additive_window",("Angular p s X","GWRatio","3197 / 10000","3 / 50","1 / 100","237201 / 10000000"))],
         "Unbounded positive-denominator ratios on odd cycles. The additive statement uses the external angular distribution and the Goemans–Williamson ratio in addition to the stated budget bounds.",["237201/10000000"])
    card("p:progress","main",[("beta_below_original_leaf",("Fin 15","allocatedCells","inWindow","orientedMinimum","LargeCut (2 / 47)","DiscreteParts 2 (1 / 16)","DiscreteParts 3 (1 / 36)","EarlierCutBounds","= x","= x * (1 - x) * L","< 489 / 20000"))],
         "15 allocation groups implement 17 dual branches; the two branches with opposite marks retain equality. The physical same-box contradiction uses original x,z,i,L, positive support, maximizing weights, a minimum cut, BCL cuts and two balanced partitions, and five typed earlier regional inputs.",["489/20000","123","57","44","19","16","867"])
    card("t:transfer","main",[("sphereFromUnweighted",("UnweightedSignlessBound c","stdSimplex","≤ c / 2")),("bclnv_spherical_bound",("15 / 94","15 / 188")),("ccz_spherical_bound",("7 / 50","7 / 100")),("higman_sims_exact",("7 / 400","7 / 100"))],
         "Uncentered optimum on the closed simplex, conditional on its respective unweighted published or preprint theorem. Attainment is a single uniform graph.",["15/188","7/100"])
    card("t:cutwindow","main",[("windowFromBCL",("LargeCut (2 / 47)","stdSimplex","∃ f","256 / 1000","266 / 1000","< 3 / 125","< 489 / 20000"))],
         "One feasible physical half satisfies both conditional implications including both density endpoints; LargeCut is the published unweighted input.",["3/125","489/20000"])
    card("t:newresults","main",[("SignLaw.cubic_window",("Angular","GWRatio","1 / 40","1 / 50","|X i j| ^ 3","464617 / 20000000")),("bipartiteGram",("corr","= 0","cap ^ 2 / 2")),("reassemble",("844561 / 12500000",)),("single_corrected_minimum",("1 / 50 <",)),("single_raw_minimum",("1 / 50 <",)),("double_corrected_minimum",("1 / 50 <",)),("double_raw_minimum",("1 / 50 <",))],
         "Cubic moment uses absolute entrywise third moments, centering and angular input. Degree-band bipartite graph has no isolated positive atom. The first- and second-saturation counterexamples use finite connected maximal witnesses and quantify over both/all four sign schedules.",["464617/20000000","844561/12500000","1/50"])
    card("c:four","cayley",[("cayley_four",("1 ∉ S","CentralSet S","g ^ 4 = 1","PSD","∃ f","8 *")),("cayley_published",("UnweightedSignlessBound (15 / 94)","≤ 15 / 752"))],
         "Central inverse-closed connection set avoids the identity. Uniform weights. The spectral equality covers d=0; a balanced sign bisection requires positive degree as stated in the theorem and corrected abstracts.",["15/752"])
    card("r:equality","rigidity",[("unit_interval_equality_ae",("AEMeasurable","Set.Icc 0 1","triangleTerm","2 / 5","1 / 50 ↔","Pentagon.adjacent","Petersen.adjacent")),("balanced_pentagon",("kernelBeta",)),("balanced_petersen",("kernelBeta",))],
         "Formal equivalence includes both directions on the Lebesgue unit interval modulo product-null sets. The written statement on a standard atomless probability space uses its measure-algebra representation.",["2/5","1/50"])
    card("i:inertia","inertia",[("connected_model",("IndexAtMost 3","ReflTransGen","OddLoop","TenSiteModel")),("physical_bound",("SmallHostBound","capacities w","≤ 1 / 50"))],
         "Physical bound takes the validated small-host estimate explicitly. Ten-site quotient conclusion is for a connected nonbipartite component.",["1/50"])
    more={}
    for name,specs in {
       "B23/24": [("exclusion_from_regional_tests",("strictWedge","connectedTest","twoTest","152779 / 6250000","< 489 / 20000")),("sufficient_budgets",("11 / 500","17 / 500","19 / 500"))],
       "boundaries":[("EarlierCutBounds.lowCut",("≤ 411 / 10000",)),("EarlierCutBounds.outsideMass",("≤ 3 / 8","23 / 50 ≤")),("EarlierCutBounds.upperMass",("exteriorMasses","4339 / 10000 ≤","< 488999 / 20000000")),("EarlierCutBounds.lowDensity",("allMinimumMasses","≤ 151 / 1000")),("EarlierCutBounds.affine",("allMinimumMasses","≤ 2 / 47"))],
       "control scope":[("fixed_control_census",("length = 42","length = 31","∃ f ∈","r.budget < 3 / 125")),("fixed_exact",("= 5 / 324",)),("census_maximum",("IsGreatest","7 / 100")),("bank_population",("1945",)),("enlarged_maximum",("IsGreatest","Insert.insert","7 / 100")),("bank_degree_band",("2 / 25","919 / 2500")),("bank_strict",("< 7 / 100",))],
       "density 23/1000":[("density_seven_twenty_fifths",("≤ 7 / 25","∃ S","≤ 1 / 25","< 23 / 1000")),("density_thirteen_fiftieths",("DensityCut","≤ 13 / 50","< 23 / 1000"))],
    }.items():more[name]=[pick(types,*k) for k in specs]
    snapshots={}
    def snapshot(file):
        p=ROOT/file; snapshots[file]=digest(p);return json.loads(p.read_bytes())
    forest=snapshot("build/forest-complete-cover.json");require((forest["lower"],forest["upper"])==(189,98886),"forest roots")
    require(189+98886==99075 and F(1,9400)+F(51,235000)==F(19,58750),"forest sums")
    dual=snapshot("build/colored-physical-closure.json");require(len(dual["cases"])==17 and
      sum(x["active"] for x in dual["cases"].values())==76196 and all(x["active"]==sum(x["side_multipliers"]) and x["ceiling_integer"]<0 for x in dual["cases"].values()),"17 duals")
    require(dual["leaf_allocation"]["groups"]==15 and dual["leaf_allocation"]["original_cells"]==867 and
      4075-867==dual["leaf_allocation"]["remaining_unclaimed"]==3208,"allocation")
    win=snapshot("build/window-controls-physical.json");require((win["strict_count"],win["small_budget_count"])==(42,31),"42 budgets")
    ints=snapshot("build/control-intervals-physical.json");require(len(ints["models"])==8 and ints["rows"]==1516,"eight physical intervals")
    sources={}
    def audited(path,needle,module=None):
        p=ROOT/path;s=p.read_text("utf8");line=next(l for l in s.splitlines() if needle in l)
        a=loc(p,s,line)
        if module:
            rec=snapshot("lean_suite/receipts/"+module+".json")
            require(rec["source"]==digest(p) and rec["olean"]==digest(p.with_suffix(".olean")),module)
            a.update(object=rec["olean"],printed_axioms=rec["output"])
        return a
    for m,t in (("Main_PolicyMartingaleCertificate","theorem archived_tree_mean"),("Main_PolicyCorrectedGroetzsch","theorem groetzsch_corrected_cost"),("Main_RegionalGuards","def strictWedge"),("Main_RegionalConnected","theorem connected_budgets"),("Main_RegionalTwoCore","theorem two_core"),("Main_DensityBoundary","theorem endpoint_high"),("Main_ForestArchiveEntire","theorem universal"),("Main_ControlIntervalsComplete","theorem eight_physical_intervals"),("Main_BipartiteGramRank","theorem three_coordinates")):
        sources[m]=audited("lean_suite/"+m+".lean",t,m)
    sources["historical_triple"]=audited("../agent_spectral_martingale/lean/R4_BipartiteGram.lean","refine ⟨gram3 x y z")
    status={}
    for lang in ("en","es"):
        p,s=docs["main"][lang]
        region=next(l for l in s.splitlines() if "488999/20000000" in l and "(3/8,23/50)" in l)
        check=region.split("488999/20000000")[0]
        require(("every minimum" in check if lang=="en" else "todos los" in check or "cada" in check or "todas las" in check),"upperMass quantifier "+lang)
        cp,cs=docs["cayley"][lang]
        abstract=cs.split("\\begin{abstract}")[1].split("\\end{abstract}")[0]
        require(("positive degree" in abstract.lower() or "degree is positive" in abstract.lower()) if lang=="en" else "grado es positivo" in abstract.lower(),"positive degree "+lang)
        status[lang]=dict(upper_mass=loc(p,s,region),positive_degree=loc(cp,cs,abstract))
    evidence={}
    for lang,(p,s) in docs["main"].items():
        evidence[lang]={t:loc(p,s,next(l for l in s.splitlines() if v in l)) for t,v in {"ordinary_budget":"122031/5000000","second_budget":"2443/100000","without_degree_cap":"152779/6250000","angular_input":"439/500","colored_quotient":"100,759" if lang=="en" else "100.759","degree_band_controls":"1,703" if lang=="en" else "1.703"}.items()}
    return dict(scope="No fresh numerical runs or external bibliography review. Independent inspection of the printed types, theorem proofs and bilingual source passages.",
        result="Reviewed the four title claims and the principal front-page statements, regional cases and finite populations.",
        front_matter=cards,additional_printed_types=more,formal_sources=sources,
        fixed_discrepancies=status,additional_editorial_locations=evidence,receipt_sha256=snapshots,
        regional_domain="All positive weights. Every oriented minimum obeys the strict mass/density/affine wedge. The connected-core branch uses one cut with the same core, two shores, strict within-degree and trace hypotheses, and z<=27/1000 (or 3/1000). The two-core branch requires absence of the first test at every minimum, one qualifying cut with exactly two ordered components and its own residual, imbalance and trace budget. The sharper numerical prices assume maximum degree<=919/2500. Removing the degree bound gives the separate unconditional-in-degree conclusion by independent-set completion.",
        bank_scope="The 42 fixed instances and 31 recorded small budgets are not assertions about arbitrary weights. The 1,945 uncentered instances have maximum 7/100; 1,703 centered degree-band records are strictly below 7/100 and adjoining uniform Higman–Sims attains 7/100. Eight intervals are not exact determinations of beta. Perturbation-specific mode enumeration is audited separately by the integrator.")
if __name__=="__main__":
    data=check()
    out=ROOT/"build/priority-type-review.json"
    out.write_text(json.dumps(data,ensure_ascii=False,indent=2)+"\n",encoding="utf8")
    print(f"{len(data['front_matter'])} front-page claims. {sum(len(v) for v in data['additional_printed_types'].values())} supplementary types. {digest(out)}")
