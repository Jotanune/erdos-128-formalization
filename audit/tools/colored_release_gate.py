"""Release gate for the finite six-site instance and its mathematical scope."""
from fractions import Fraction
from colored_physical_closure import BASE,NS,MODULE,final_receipt
from colored_exact_contraction import read,sha
from colored_prior_wedge import prior

def audit(modules,geometry,registered,per_type):
    frozen=BASE/"build/colored-physical-closure.json"
    d=final_receipt()
    assert d==read(frozen)
    cases=d["cases"]
    assert d["case_count"]==len(cases)==len(registered["cases"])==len(per_type)==17
    assert set(cases)==set(registered["cases"])=={c["proof"] for c in per_type.values()}
    assert all(Fraction(c["ceiling"])==Fraction(cases[c["proof"]]["ceiling_integer"],10**14) for c in per_type.values())
    assert d["all_orbits"]=={"ordinary":1031,"gram":1031,"marked":5927}
    pairs=sum(c["refinements"] for c in per_type.values())
    assert all(c["refinements"]==5927 for c in per_type.values()) and pairs==100759
    assert registered["active"]==d["active_multipliers"]==sum(c["active"] for c in cases.values())==76196
    assert {q["index"] for q in cases.values()}==set(range(17))
    assert len({q["lean"] for q in cases.values()})==17
    closure=d["compiled_local_dependencies"]
    for name,pin in closure.items():
        rec=modules[name]
        assert (rec["source"],rec["olean"],rec["receipt_sha256"])==(pin["source"],pin["olean"],pin["receipt_sha256"]),name
    theorem=NS+".beta_below_original_leaf"
    expected=sorted([c["lean"] for c in cases.values()]+[NS+".excludes_original",NS+".excludes_allocated",NS+".excludes_regional_leaf",theorem])
    assert modules[MODULE]["declarations"]==expected
    required={"Main_ColoredLeafAllocation":["allocate_original","physical_allocations","allocated_covers"],
              "Main_ColoredPhysicalBridge":["excludes_checked"],"Main_ColoredWedgeSource":["EarlierCutBounds.wedge"],
              "Main_ColoredRegionalSource":["RegionalPoint.prices"],"Main_ColoredGramsOnPacket":["CutInstance.gram_payment"],
              "Main_ColoredExtensionsOnPacket":["CutInstance.lower_payment"],"Main_ColoredPrimaryCollection":["CutInstance.base_payment"],
              "Main_ColoredMarkedLedger":["CutInstance.marked_payment"]}
    for name,needed in required.items():
        assert name in closure and all(NS+"."+item in modules[name]["declarations"] for item in needed),name
    imports=d["previous_region_inputs"]
    assert imports==prior()
    roles=("lowCut","outsideMass","upperMass","lowDensity","affine")
    assert all(imports[r]["scope_line"]==3 and len(imports[r]["files"])==4 for r in roles)
    allocation=d["leaf_allocation"]
    assert allocation["theorem"]==theorem and allocation["receipt_sha256"]==sha(BASE/"build/colored-box-receipts.json")
    assert allocation["original_cells"]==geometry["closed_leaves"]==867
    assert allocation["remaining_unclaimed"]==geometry["remaining_leaves"]==3208
    coverage=BASE.parent/"agent_489_boxes/round3_verified_coverage.json"
    assert sha(coverage)==geometry["inputs"][coverage.name]
    left=read(coverage)["remaining"]
    assert len(left)==16 and sum(map(len,left.values()))==3208
    groups=geometry["groups"]
    assert allocation["groups"]==len(groups)==15 and geometry["strict_ceilings"]==17
    closed=set();used=set();split=set()
    for group in groups:
        regimes={r["regime"] for r in group["proofs"]}
        assert regimes in ({"any"},{"small","large"})
        if len(regimes)==2:split.add(group["origin"])
        for r in group["proofs"]:
            q=cases[r["id"]]
            assert q["active"]==sum(q["side_multipliers"]) and r["id"] not in used
            assert Fraction(r["ceiling"])==Fraction(q["ceiling_integer"],10**14)<0
            used.add(r["id"])
        ids=group["ordered_leaf_ids"]
        assert len(set(ids))==len(ids) and not closed.intersection(ids)
        closed.update(ids)
    assert used==set(cases) and split=={"74","75"} and len(closed)==867
    summaries={role:{"scope":imports[role]["mathematical_scope"],"hashes":imports[role]["files"]} for role in roles}
    return {"physical_exclusion":theorem,"physical_instance_module":MODULE,
            "source":modules[MODULE]["source"],"object":modules[MODULE]["olean"],"receipt_sha256":sha(frozen),
            "cases":len(cases),"active_multipliers":d["active_multipliers"],"joint_negative_pairs":pairs,
            "gram_blocks":63*len(cases),"orbit_populations":d["all_orbits"],"physical_groups":len(groups),
            "covered_original_leaves":len(closed),"residual_leaves_outside_result":sum(map(len,left.values())),"residual_origins":len(left),
            "paired_quota_origins":sorted(split),"boundary_coverage":{"theorem":NS+".allocate_original",
            "small":"marked mass <= quota","large":"quota <= marked mass","equality":"both branches apply"},
            "earlier_cut_hypotheses":summaries,"all_minima_wedge_lemma":NS+".EarlierCutBounds.wedge",
            "degree_cap_derivation":NS+".RegionalPoint.prices",
            "published_hypotheses":["LargeCut (2/47)","DensityCut (Iio (2486/10000)) (1/25)",
                "DensityCut (Ioi (3197/10000)) (1/25)","DiscreteParts 2 (1/16)","DiscreteParts 3 (1/36)"],
            "transitive_modules":len(closure),"finite_evaluation":"Lean.ofReduceBool"}
