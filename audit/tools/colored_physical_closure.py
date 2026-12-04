"""Link every original packet to its physical graph and audit the completed instance."""
import json
import re
from colored_exact_contraction import BASE,OUT,read,sha
from colored_run_orbits import verified
from colored_complete_orbits import build

NS="SparseHalfSuite.ColoredCuts.FlagEncoder"
MODULE="Main_ColoredPhysicalClosure"
ROOT=BASE/"lean_suite"
KEYS=("ordinary","marked","gram")

def identifiers():
    cases=sorted(read(OUT/"manifest.json")["cases"])
    assert len(cases)==17
    return [(n, re.sub(r"[^a-zA-Z0-9_]", "_", n.split(".json")[0].removeprefix("round3_cert_"))) for n in cases]

def source():
    head="""import Main_ColoredPhysicalBridge
import Main_ColoredLeafAllocation
import Main_ColoredWedgeSource
import Main_ColoredAllOrdinaryPrices
import Main_ColoredAllMarkedPrices
open Finset R3Spectral
namespace SparseHalfSuite.ColoredCuts.FlagEncoder
open Cuts MaskCode IntegerLedger Minimum PentagonGluing DegreeReduction CubicLaw PathStructure

variable {I:Type} [Fintype I] [DecidableEq I] {E:I→I→Prop} [DecidableRel E]
variable {S:Finset I} {w:V I} {x z L:ℝ}

theorem excludes_original (i:Fin 17):¬CutInstance i E S w x z L:=
  excludes_checked all_ordinary_prices all_marked_prices i

/-- The selected quota branch exists also at equality, where either certificate suffices. -/
theorem excludes_allocated (g:Fin 15) (leaf:WindowBox) (member:leaf∈allocatedCells g)
    (point:inWindow (coord4 x z (insideCost (matrixOf E) w S) L) leaf):¬FrontierPoint E S w x z L:=by
  intro h
  obtain ⟨i,hit⟩:=allocate_original h g leaf member point
  exact excludes_original i hit

theorem excludes_regional_leaf (g:Fin 15) (leaf:WindowBox) (member:leaf∈allocatedCells g)
    (point:inWindow (coord4 x z (insideCost (matrixOf E) w S) L) leaf):¬RegionalPoint E S w x z L:=
  fun h=>excludes_allocated g leaf member point h.prices

theorem beta_below_original_leaf (g:Fin 15) (leaf:WindowBox) (member:leaf∈allocatedCells g)
    (point:inWindow (coord4 x z (insideCost (matrixOf E) w S) L) leaf)
    (sym:Symmetric E) (irr:Irreflexive E) (tf:TriangleFree E) (hw:capacities w) (positive:∀ v,0<w v)
    (maximum:∀ v,capacities v→beta (matrixOf E) v≤beta (matrixOf E) w) (minS:TraceCut.orientedMinimum E w S)
    (bip:R4Rounding.LargeCut (2/47)) (low:DensityCut (Set.Iio (2486/10000)) (1/25))
    (high:DensityCut (Set.Ioi (3197/10000)) (1/25)) (bi:DiscreteParts 2 (1/16)) (tri:DiscreteParts 3 (1/36))
    (earlier:EarlierCutBounds E w) (mass:value w S=x)
    (right:energy (matrixOf E) (shore w Sᶜ)=shoreJ coloredThreshold x z)
    (cost:form (matrixOf E) (shore w S) (shore w Sᶜ)=x*(1-x)*L):beta (matrixOf E) w<489/20000:=by
  by_contra! bad
  exact excludes_regional_leaf g leaf member point
    ⟨sym,irr,tf,hw,positive,maximum,minS,earlier.wedge sym irr tf hw bip low high bad,bad,bi,tri,low,mass,right,cost⟩
"""
    pairs=identifiers()
    blocks=[f"theorem excludes_{tag}:¬CutInstance ({j}:Fin 17) E S w x z L:=excludes_original _" for j,(_,tag) in enumerate(pairs)]
    prints=[f"#print axioms {NS}.{t}" for t in ("excludes_original","excludes_allocated","excludes_regional_leaf","beta_below_original_leaf",*["excludes_"+tag for _,tag in pairs])]
    return "\n".join([head,*blocks,"end "+NS,*prints])+"\n"

def final_receipt():
    from colored_final_receipt import receipt
    from colored_physical_register import register
    joint=receipt()
    reg=register()
    path=ROOT/(MODULE+".lean")
    assert path.read_text(encoding="utf-8")==source()
    proof=verified(MODULE)
    assert proof
    from lean_legacy_replay import certificate
    from rebuild_lean import STATE,inputs
    prior=read(STATE)["verified"]
    compiled={}
    def visit(name):
        if name in compiled:return
        src=ROOT/(name+".lean")
        assert src.is_file(),name
        key=inputs(name)
        r=verified(name)
        evidence="direct_import_receipt"
        if not r:
            r=read(ROOT/"receipts"/(name+".json"))
            assert "local_import_sha256" not in r and r["source"]==key[0] and r["olean"]==sha(src.with_suffix(".olean")),name
            if prior.get(name)==key:evidence="clean_rebuild"
            else:
                assert certificate(name,key),name
                evidence="bit_identical_independent_rebuild"
        assert r["threads"]==1 and 0<r["seconds"]<r["timeout_seconds"]<=60 and "version 4.21.0," in r["version"],name
        names=re.findall(r"'([\w.]+)' (?:depends on axioms: \[(.*?)\]|(does not depend on any axioms))",r["output"],re.S)
        assert names and all(set(x.strip() for x in ax.split(",") if x.strip()) <= {"propext","Classical.choice","Quot.sound","Lean.ofReduceBool"} for _,ax,_ in names),name
        compiled[name]={"source":r["source"],"olean":r["olean"],"receipt_sha256":sha(ROOT/"receipts"/(name+".json")),
                        "import_verification":evidence,"imports":key[1],"seconds":r["seconds"],
                        "compiled_evaluation":any("Lean.ofReduceBool" in ax for _,ax,_ in names),"printed_declarations":len(names)}
        for dep in key[1]:
            visit(dep)
    visit(MODULE)
    from colored_prior_wedge import prior
    from colored_leaf_allocation import source as allocation
    from colored_receipt_boxes import run as physical_boxes
    geom=physical_boxes();assert (ROOT/"Main_ColoredLeafAllocation.lean").read_text(encoding="utf-8")==allocation()
    raw=read(OUT/"manifest.json"); archive=BASE.parent/"agent_489_boxes"
    assert sha(BASE/"build/colored-linear-recipes.json")==raw["linear_sha256"]
    assert sha(BASE/"build/colored-per-type.json")==raw["ceiling_sha256"]
    assert sha(OUT/"owner.txt")==raw["owner_sha256"]
    sources=("round3_integer_base.pkl.gz","round3_local_products.pkl.gz","round3_integer_features.pkl.gz",
             "round3_integer_cuts.pkl.gz","round3_integer_alt.pkl.gz","round3_features.pkl.gz")
    assert set(raw["source_sha256"])==set(sources)
    assert all(sha(archive/n)==raw["source_sha256"][n] for n in sources)
    assert all(sha(OUT/f"columns{k}.txt")==raw["atlas"][str(k)]["sha256"] for k in (0,1))
    outcome={}
    for j,(original,tag) in enumerate(identifiers()):
        case=joint["cases"][j]
        assert case["original"]==original and case["sha256"]==reg["cases"][original]["certificate_sha256"]
        name=original.split("#")[0];assert re.fullmatch(r"round3_cert_[a-z0-9_.]+\.json",name)
        assert sha(archive/name)==case["sha256"]
        assert sha(OUT/f"structure{j:02}.json")==case["factors_projections_sha256"]
        for side,values in enumerate(raw["cases"][original]["sides"]):
            assert sha(OUT/f"weights{j:02}{side}.txt")==values["weight_sha256"]
            assert sha(OUT/f"caps{j:02}{side}.txt")==values["ceiling_sha256"]
        result=NS+".excludes_"+tag
        assert "'"+result+"' depends on axioms" in proof["output"]
        outcome[original]={"index":j,"lean":result,"certificate_sha256":case["sha256"],
           "active":case["active"],"side_multipliers":reg["cases"][original]["sides"],
           "ceiling_integer":case["negative_integer_ceiling"],"payload_sha256":case["factors_projections_sha256"]}
    counts={}
    for k in KEYS:
        table=read(BASE/"build"/("colored-orbit-"+k+".json"))
        assert table["population"]==table["verified"] and build(k)==(ROOT/("Main_ColoredAll"+k.title()+"Prices.lean")).read_text(encoding="utf-8")
        counts[k]=table["verified"]
    assert sum(c["active"] for c in outcome.values())==76196
    return {"scope":"The same finite weighted graph, minimum cut, original rational box and branch enter both sides of each contradiction. The typed external hypotheses are exactly the fields of CutInstance.","previous_region_inputs":prior(),"physical_hypotheses":"Main_ColoredFrozenContext.lean:CutInstance","regional_hypotheses":"Main_ColoredRegionalSource.lean:RegionalPoint","cases":outcome,"case_count":17,
      "active_multipliers":76196,"all_orbits":counts,"original_archive_index":sha(OUT/"manifest.json"),
      "joint_register_sha256":sha(BASE/"build/colored-joint-register.json"),"compiled_local_dependencies":compiled,
      "leaf_allocation":{"theorem":NS+".beta_below_original_leaf","regional_exclusion":NS+".excludes_regional_leaf","expanded_conditions":NS+".excludes_allocated","groups":len(geom["groups"]),"original_cells":geom["closed_leaves"],
        "receipt_sha256":sha(BASE/"build/colored-box-receipts.json"),"remaining_unclaimed":geom["remaining_leaves"]},
      "compiled_evaluation":"Lean.ofReduceBool for finite archive, orbit prices and stored geometry; no user axioms."}

if __name__=="__main__":
    import sys
    if sys.argv[1]=="emit":
        for k in KEYS:
            assert verified("Main_ColoredAll"+k.title()+"Prices"),k
        (ROOT/(MODULE+".lean")).write_text(source(),encoding="utf-8",newline="\n")
    elif sys.argv[1]=="receipt":
        d=final_receipt()
        dst=BASE/"build/colored-physical-closure.json"
        dst.write_text(json.dumps(d,ensure_ascii=False,indent=2)+"\n",encoding="utf-8")
        print(len(d["cases"]),d["active_multipliers"],sha(dst))
    elif sys.argv[1]=="verify":
        d=final_receipt()
        dst=BASE/"build/colored-physical-closure.json"
        assert read(dst)==d
        print("verified",len(d["cases"]),d["active_multipliers"],d["leaf_allocation"]["original_cells"],sha(dst))
    else:raise SystemExit("use emit, receipt or verify")
