"""Scoped certificate index. A joint tensor inequality and a physical contradiction are distinct claims."""
from pathlib import Path
import json
import re
from colored_exact_contraction import BASE,OUT,read,sha
from colored_ledger_tables import NS

MASK="SparseHalfSuite.ColoredCuts.MaskCode"

def arithmetic_axioms():
    sites={"Main_ColoredLedgerColumns":NS+".column_dimensions",
           "Main_ColoredCollectionData":NS+".extension_dimensions",
           "Main_ColoredCoverData":MASK+".orbit_checks",
           "Main_ColoredCollectionFirst":NS+".batch01",
           "Main_ColoredCollectionCase00":NS+".Archive00.raw_weights"}
    sites.update({f"Main_ColoredDualBatch{i:02}":NS+f".batch{i:02}" for i in (5,9,13)})
    sites.update({f"Main_ColoredLedgerCase{i:02}":NS+f".Archive{i:02}.exact_charges" for i in range(5)})
    derived={NS+f".Archive{i:02}."+name for i in range(17) for name in ("exact_charges","raw_weights","negative")}
    derived.add(NS+".all_negative")
    derived.update(MASK+"."+s for s in ("dimensions","permutations_valid","uncolored_cover","colored_cover","marked_cover","archived_cover","common_physical_law"))
    return sites,derived-set(sites.values())

def expected_axioms():
    """Enumerated finite checks and the theorems whose proofs genuinely use them."""
    sites,derived=arithmetic_axioms()
    flag="SparseHalfSuite.ColoredCuts.FlagEncoder."
    sites["Main_ColoredPermutationEnumeration"]=MASK+".permutation_ranks"
    sites["Main_ColoredObservationCost"]=NS+".physical_owner_check"
    derived.add(NS+".observed_negative")
    sites["Main_ColoredProjectionShape"]=NS+".projection_programs"
    derived.update(MASK+"."+n for n in ("enumeration_mean","choose_spec","chosen_models","chosen_prices"))
    roots=BASE/"lean_suite"
    planned={
        "Main_ColoredPhysicalOperands":("operands_match",["geo_in_bank","CutInstance.operand_price","CutInstance.operand_sum"]),
        "Main_ColoredAxisGeometry":("axis_checked",["axis_factors","physical_axes","marked_axis","plain_axis"]),
        "Main_ColoredAxisLayout":("axis_layout",[]),
        "Main_ColoredFamilyData":("actual_axes",[]),
        **{f"Main_ColoredFamilyTape{i:02}":(f"original_formulas_{i:02}",[]) for i in range(0,17,4)},
        "Main_ColoredGramOrbitData":("flag_dimensions",[]),
        "Main_ColoredBaseKindsData":("primitive_dimensions",[]),
        "Main_ColoredOrdinaryData":("ordinary_dimensions",[]),
        "Main_ColoredSmallerCoverData":("smaller_orbits",["lower5_cover","lower4_cover"]),
        "Main_ColoredLowerHeaders":("lower_headers",["rank5","rank4","head0","head1","head3"]),
        "Main_ColoredGramLocations":("gram_locations",["GramSlot.recovers","cell_unique"]),
        "Main_ColoredPrimaryOwners":("plain_geometry",["plain_coordinate","base_descriptor","geo_descriptor","plain_owner_unique"]),
        "Main_ColoredMarkDescriptors":("mark_descriptors",["mark_description"]),
        "Main_ColoredProjectionOwners":("projection_owners",["projection_owner_5","projection_owner_4"]),
    }
    for module,(head,tails) in planned.items():
        if (roots/(module+".lean")).is_file():
            sites[module]=flag+head
            derived.update(flag+n for n in tails)
    for path in roots.glob("Main_ColoredLower[013]Batch[0-9][0-9][0-9][0-9].lean"):
        part,start=path.stem.split("Lower")[-1].split("Batch")
        sites[path.stem]=flag+f"lower_{part}_{start}"
    for path in roots.glob("Main_ColoredOriginalGrams[0-9][0-9].lean"):
        sites[path.stem]=flag+"original_grams_"+path.stem[-2:]
    for stem,prefix in (("Main_ColoredGramOrbit","orbit_"),("Main_ColoredOrdinaryOrbit","ordinary_"),("Main_ColoredMarkedOrbit","marked_")):
        for path in roots.glob(stem+"[0-9][0-9][0-9][0-9].lean"):
            terminal=prefix+path.stem[-4:]
            if "_computed_" in path.read_text(encoding="utf-8"):
                sites[path.stem]=flag+prefix+"computed_"+path.stem[-4:]
                derived.add(flag+terminal)
            else:sites[path.stem]=flag+terminal
    derived.update(flag+n for n in ("labelled_histogram","normalized_orbit","primary_sound","marked_enumeration_mean","MarkAtlas.normalized_expectation","marked_field_price","CutInstance.marked","CutInstance.ordinary","mark_primitive_price","CutInstance.marked_ledger","CutInstance.marked_payment","primary_field_price","signed_0","signed_1","all_gram_prices","own_slot","ordered_location","forward_location","slot_points","oriented_slot","position_range","fields0","fields1","fields2","fields3"))
    derived.update(flag+n for n in (
        "stage_count","GramSlot.label_port","GramSlot.port_price","GramSlot.expectation_port","GramSlot.moment_symmetric",
        "GramSlot.physical_payment","packed_original","CutInstance.gram_payment","CutInstance.core_projection","CutInstance.cut_projection",
        "base_flag_cap","base_owns","geo_owns","ordinary_owns","bases_off","geos_off","simples_off","scalar_owner","constant_port","simple_port",
        "base_port","geo_port","plain_factor","CutInstance.plain_port","CutInstance.base_port_price","prefix_five_cap","prefix_four_cap",
        "CutInstance.prefix_five","CutInstance.prefix_four","CutInstance.projection_frequencies","library_nodup","fixed_bill","basic_bills",
        "mass_bill","wage_bill","wedge_bill", "CutInstance.pay_core","CutInstance.pay_subcut","original_extensions",
        "CutInstance.extension_line","CutInstance.lower_payment","CutInstance.sample_mass","CutInstance.sample_large",
        "CutInstance.sample_extras","CutInstance.sample_wedge","CutInstance.sample_primary","CutInstance.plain_ledger",
        "CutInstance.base_payment","excludes_checked"))
    for kind in ("ordinary","marked"):
        if (roots/("Main_ColoredAll"+kind.title()+"Prices.lean")).is_file():
            derived.add(flag+"all_"+kind+"_prices")
    if (roots/"Main_ColoredPhysicalClosure.lean").is_file():
        from colored_physical_closure import identifiers
        tails=["excludes_original","excludes_allocated","excludes_regional_leaf","beta_below_original_leaf"]
        tails+=["excludes_"+tag for _,tag in identifiers()]
        derived.update(flag+n for n in tails)
    return sites,derived

def receipt():
    from colored_compact_batches import sources
    from colored_cover_tables import emit as cover
    from colored_joint_register import source as joint
    from colored_physical_register import register
    root=BASE/"lean_suite"
    m=read(OUT/"manifest.json");grouped=register()
    cases=[]
    for i,(name,case) in enumerate(sorted(m["cases"].items())):
        block="Main_ColoredCollectionCase00" if i==0 else "Main_ColoredCollectionFirst" if i<=4 else f"Main_ColoredDualBatch{5+4*((i-5)//4):02}"
        casefile=f"Main_ColoredLedgerCase{i:02}" if i<=4 else block
        label=grouped["cases"][name]
        assert case["archive"]==label["certificate_sha256"]
        pair={k:case[k] for k in ("negative_integer_ceiling","factors_projections_sha256")}
        cases.append(dict(original=name,sha256=case["archive"],regime=label["regime"],phase=label["phase"],active=label["distinct_active"],
                          checked_columns=",".join(map(str,[x["size"] for x in case["sides"]])),source_inputs="structure"+f"{i:02}.json",
                          constructor_module=block,arithmetic_module=casefile,joint=NS+f".Archive{i:02}.negative",**pair))
    expected,_=sources();expected["Main_ColoredCoverData"]=cover();expected["Main_ColoredJointRegister"]=joint()
    assert all((root/(k+".lean")).read_bytes()==v.encode() for k,v in expected.items())
    sites,derived=arithmetic_axioms();all_names=set(expected)|{"Main_ColoredIntegerLedger","Main_ColoredLedgerOwner","Main_ColoredCollectionProgram",
        "Main_ColoredCollectionReader","Main_ColoredCollectionSemantics","Main_ColoredMaskCode","Main_ColoredCoverWitness","Main_ColoredCoverLaw","Main_ColoredJointReader"}
    seen=set();compiled={}
    for mod in sorted(all_names):
        file=root/(mod+".lean");rr=root/"receipts"/(mod+".json")
        rec=read(rr);assert sha(file)==rec["source"] and sha(root/(mod+".olean"))==rec["olean"] and rec["threads"]==1 and 0<rec["seconds"]<60,mod
        for q,ax in re.findall(r"'([\w.]+)' depends on axioms: \[(.*?)\]",rec["output"],re.S):
            have={x.strip() for x in ax.split(",")};assert have<={"propext","Classical.choice","Quot.sound","Lean.ofReduceBool"}
            if "Lean.ofReduceBool" in have:seen.add(q)
        compiled[mod]=dict(source=rec["source"],olean=rec["olean"],seconds=rec["seconds"],receipt_sha256=sha(rr))
    assert seen==set(sites.values())|derived,seen^(set(sites.values())|derived)
    assert sum(c["active"] for c in cases)==76196
    return dict(cases=cases,compiled=compiled,scale=m["scale"],physical_register_sha256=sha(BASE/"build/colored-physical-register.json"),
        exact_contraction_sha256=sha(OUT/"manifest.json"),theorem=NS+".all_negative",geometric_cover=MASK+".common_physical_law",
        scope="Original linear recipes, integer Gram factors, projection and both contracted sides have a joint negative upper bound on the same owned type. A physical orbit identity for every primitive and its row bundle remains a separate requirement.")

if __name__=="__main__":
    d=receipt()
    target=BASE/"build/colored-joint-register.json";target.write_text(json.dumps(d,indent=2)+"\n",encoding="utf-8")
    print(len(d["cases"]),sum(c["active"] for c in d["cases"]),sha(target))
