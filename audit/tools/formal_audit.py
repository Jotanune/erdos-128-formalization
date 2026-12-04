"""Verify the frozen sources, compiled objects and literal Lean receipts."""
from pathlib import Path
import re
from census import OUT, SP, read, dump, sha
from assemble import DOCS

STANDARD = {"propext", "Quot.sound", "Classical.choice"}
COMPILED_ENUMERATION = "SparseHalfSuite.PivotCensus.exact_pivots"
COLOUR_TABLES = {f"Rigidity_OccurrenceTable{n:02}" : f"SparseHalfSuite.Graphon.Table{n:02}.verified"
                 for n in (3,4,5,6,7,8,9,10,12)}
SIGNED_WITNESSES = [kind+str(policy)+str(signs) for kind, count in (("Once",2),("Twice",4)) for policy in range(2) for signs in range(count)]
SIGNED_MINIMA = [depth+"_"+rule+"_minimum" for depth in ("single","double") for rule in ("corrected","raw")]
COMPILED_CLOSURE = {
    *(f"SparseHalfSuite.ReplayBounds.{key}.{decl}" for key in SIGNED_WITNESSES for decl in ("bill","physical_cost")),
    *(f"SparseHalfSuite.ReplayBounds.{decl}" for decl in SIGNED_MINIMA),
    *COLOUR_TABLES.values(),
    *(f"SparseHalfSuite.Graphon.{n}" for n in ("twelve_listed_cost","twelve_occurrence_cost","finite_regular_cost","finite_regular_sites","BinaryStep.third_cost","positive_surplus_cost","finite_marked_cost","finite_marked_window","mark_radius","finite_four_mark_window","finite_third_window","regular_third_graphon","unrestricted_third_window","third_stability_constants")),
    COMPILED_ENUMERATION,
    *(f"SparseHalfSuite.ReplayBounds.{name}" for name in ("tree_bill_pass","archived_bill","archived_tree_mean","archived_modal_barrier")),
    "SparseHalfSuite.PivotCensus.interface_bounds",
    *(f"SparseHalfSuite.PentagonForest.{name}" for name in
      ("centered_pentagon_forest", "physical_forest", "path_halves")),
    *(f"SparseHalfSuite.PentagonGluing.{name}" for name in
      ("path_law", "physical_path_cut", "arc_halves", "long_cycle_law",
       "pentagon_cycle_law", "pentagon_cycles")),
}
QUOTES = re.compile(r"'([^']+)' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])",re.S)
def check_formal():
    archived = {}
    census = read(OUT/"build/source-census.json")["lean"]
    assert len(census) == 94
    for name in sorted(census):
        src = SP / "lean" / (name+".lean")
        obj = src.with_suffix(".olean")
        receipt = src.with_suffix(".receipt.json")
        rec = read(receipt)
        assert rec["module"] == name and "version 4.21.0," in rec["version"]
        assert sha(src) == rec["source"] == census[name]["source"]
        assert sha(obj) == rec["olean"] == census[name]["olean"]
        assert sha(receipt) == census[name]["receipt"]
        archived[name] = dict(census[name])
    assert sum(row["native"] for row in archived.values()) == 19
    base = OUT / "lean_suite"
    new = {}
    from itertools import chain
    from forest_direct_tables import receipts as explicit_panels
    from forest_direct_packed import receipts as compact_panels
    panel_decls={module:decl for _,_,(module,_,decl) in chain(explicit_panels(3),compact_panels(137))}
    assert len(panel_decls)==68
    from forest_subdivision_tables import batches as subdivision_batches
    split_decls={module:decl for _,(module,decl,_) in subdivision_batches()}
    assert len(split_decls)==123 and not split_decls.keys() & panel_decls.keys()
    panel_decls.update(split_decls)
    from forest_joint_tables import records as joint_records
    from forest_joint_packed import batches as joint_batches
    joint_receipt = read(OUT/"build/forest-joint-coverage.json")
    joint_deps = set()
    for _,(name,terminal,_) in joint_records():
        if name in joint_receipt["single"]["modules"]:
            panel_decls[name]=terminal.rsplit(".",1)[0]+".checked"
            joint_deps.add(terminal)
    for block in joint_receipt["packed"]["blocks"]:
        for _,(name,decl,_) in joint_batches(block):
            if name in joint_receipt["packed"]["modules"]:
                panel_decls[name]=decl
    from forest_correlated_tables import expected_axioms
    extra_sites,correlated_deps=expected_axioms()
    panel_decls.update(extra_sites)
    for category in ("direct_correlated","clipped_historical","clipped_joint","clipped_joint_hulls","shared_centered_hulls","last_centered_rows","direct_remaining_rows"):
        panel_decls.update(joint_receipt[category]["modules"])
    from forest_direct_cor_delivery import loadblock, check_file
    from forest_direct_cor_tables import render as pilot_renderer
    pilot="Main_ForestDirectCorPilot1"
    panel_decls[pilot]=check_file(pilot,loadblock(0)[:1],pilot_renderer)
    assert panel_decls[pilot]
    panel_decls["Main_ForestArchiveInstance"]="SparseHalfSuite.Cuts.Archive.Historical.counts"
    panel_decls["Main_ForestArchiveLower"]="SparseHalfSuite.Cuts.Archive.Historical.lower_pass"
    joint_deps.add("SparseHalfSuite.Cuts.Archive.Historical.lower_root")
    from forest_upper_baseline import generate as upper_baseline
    original_upper, upper_receipt = upper_baseline()
    assert original_upper.encode() == (base/"Main_ForestArchiveUpperBaseline.lean").read_bytes()
    assert upper_receipt == read(OUT/"build/forest-upper-baseline.json")
    prefix = "SparseHalfSuite.Cuts.Archive.Historical.UpperBaseline."
    panel_decls["Main_ForestArchiveUpperBaseline"]=prefix+"accepted"
    joint_deps.add(prefix+"physical")
    if (base/"receipts/Main_ForestArchiveCohort.json").is_file():
        joint_deps.update("SparseHalfSuite.Cuts.Archive."+q for q in ("historical_margin","indexed_mask"))
    from forest_upper_book_batches import generate as upper_batch
    for p in (OUT/"build/forest-upper-books").glob("*.json"):
        match=re.fullmatch(r"Main_ForestArchiveUpper([A-Za-z]+)(\d{3})_(\d{3})",p.stem)
        assert match,p
        family,group,block=match.groups()
        if not (base/"receipts"/p.name).is_file():
            continue
        mod,ns,src,snapshot=upper_batch(family,int(block),int(group))
        assert src.encode()==(base/(mod+".lean")).read_bytes() and snapshot==read(p),mod
        panel_decls[mod]=ns+".accepted"
        joint_deps.add(ns+".physical")
    if (base/"receipts/Main_ForestArchiveBitCohort.json").is_file():
        joint_deps.add("SparseHalfSuite.Cuts.Archive.indexedBits_active")
    from forest_archive_mask import render as render_mask
    for p in (base/"receipts").glob("Main_ForestMask*.json"):
        mod,ns,src,_=render_mask("Main_ForestArchiveUpper"+p.stem.removeprefix("Main_ForestMask"))
        assert mod==p.stem and src.encode()==(base/(mod+".lean")).read_bytes()
        panel_decls[mod]=ns+".checked"
    from forest_vector_last import index as last_index
    last_modules,_=last_index()
    panel_decls.update(last_modules)
    if (base/"receipts/Main_ForestArchiveLastShelf.json").is_file():
        from forest_upper_last_shelf import PAIR,pair_spec
        src,events=pair_spec()
        assert len(events)==28 and src.encode()==(base/(PAIR+".lean")).read_bytes()
        joint_deps.add("SparseHalfSuite.Cuts.Archive.Historical.LastPairs.exactPairs")
    if any((base/"receipts").glob("Main_ForestArchiveLastShelf[0-9].json")):
        from forest_upper_last_shelf import pieces
        for mod,ns,src,events in pieces():
            if (base/"receipts"/(mod+".json")).is_file():
                assert (base/(mod+".lean")).read_bytes()==src.encode() and len(events)==7
                panel_decls[mod]=ns+".exactPairs"
    if (base/"receipts/Main_ForestArchiveEntire.json").is_file():
        from forest_archive_final import final_source
        entire_src,entire_names=final_source()
        assert (base/"Main_ForestArchiveEntire.lean").read_bytes()==entire_src.encode()
        frozen=read(OUT/"build/forest-complete-cover.json")
        assert frozen["source"]==sha(base/"Main_ForestArchiveEntire.lean") and frozen["traversals"]==entire_names
        scope="SparseHalfSuite.Cuts.Archive.Historical.Entire."
        panel_decls["Main_ForestArchiveEntire"]=scope+"full"
        joint_deps.update((scope+"universal",scope+"nominal"))
    from colored_final_receipt import expected_axioms as colored_numbers
    from forest_direct_cor_axioms import expected_axioms as direct_numbers
    colored_sites,colored_dependencies=colored_numbers()
    from spherical_exact_examples import verified as verify_spherical_controls
    spherical_examples=verify_spherical_controls()
    assert spherical_examples==read(OUT/"build/spherical-exact-examples.json")
    panel_decls["Main_SphericalExactHundred"]="SparseHalfSuite.SphericalExact.higman_sims_table"
    joint_deps.add("SparseHalfSuite.SphericalExact.higman_sims_exact")
    if (base/"receipts/Main_ControlExtremaHundreds.json").is_file():
        joint_deps.add("SparseHalfSuite.ControlExtrema.higman_sims_hundred")
    if (base/"receipts/Main_CensusBatches.json").is_file():
        from census_physical import BATCH_DECLS, NAMESPACE as census_namespace
        joint_deps.update(census_namespace + name for name in BATCH_DECLS)
    if (OUT/"build/centered-census-tables.json").is_file():
        from centered_census_receipt import expected_axioms as centered_census_axioms
        centered_sites, centered_descendants = centered_census_axioms()
        panel_decls.update(centered_sites)
        joint_deps.update(centered_descendants)
    from control_extrema_fields import expected_axioms as control_table_axioms
    ordinary_sites, ordinary_consequences=control_table_axioms()
    panel_decls.update(ordinary_sites)
    joint_deps.update(ordinary_consequences)
    panel_decls.update(colored_sites)
    from site_law_receipt import DEFS as site_reader_definitions, expected_axioms as site_number_axioms
    site_numbers,site_consequences=site_number_axioms()
    panel_decls.update(site_numbers)
    joint_deps.update(site_consequences)
    row_sites,row_dependencies=direct_numbers()
    if (OUT/"build/control-intervals-plan.json").is_file():
        from control_intervals_receipt import expected_axioms as interval_table_axioms
        interval_sites,interval_consequences=interval_table_axioms()
        assert row_sites.keys().isdisjoint(interval_sites)
        row_sites.update(interval_sites)
        row_dependencies.update(interval_consequences)
    # The physical theorem may inherit a numerical axiom from multiple independent checks.
    for mod in row_sites:
        panel_decls.pop(mod,None)
    expected_compiled=(COMPILED_CLOSURE|set(panel_decls.values())|joint_deps|correlated_deps|
                       colored_dependencies|row_dependencies|set(chain.from_iterable(row_sites.values())))
    observed_compiled = set()
    for src in sorted(base.glob("*.lean")):
        name = src.stem
        obj = src.with_suffix(".olean")
        receipt = base / "receipts" / (name+".json")
        rec = read(receipt)
        assert rec["module"] == name and sha(src) == rec["source"] and sha(obj) == rec["olean"], name
        assert "version 4.21.0," in rec["version"] and rec["threads"] == 1 and 0 < rec["seconds"] < rec["timeout_seconds"] <= 60
        text = src.read_text(encoding="utf-8")
        assert not re.search(r"\b(?:sorry|admit|sorryAx|axiom|unsafe|implemented_by)\b",text), name
        queried = re.findall(r"^#print axioms ([\w.]+)$",text,re.M)
        printed = {}
        for literal, listing in QUOTES.findall(rec["output"]):
            declaration = literal
            if literal.startswith("_private."):
                private = re.fullmatch(r"_private\."+re.escape(name)+r"\.\d+\.([\w.]+)",literal)
                assert private, (name,literal)
                declaration = private.group(1)
                private_names = re.findall(r"^private (?:theorem|lemma) ([\w.]+)",text,re.M)
                assert declaration in queried and any(declaration.endswith("."+p) for p in private_names), (name,literal)
            assert declaration not in printed, (name,literal)
            printed[declaration] = listing
        assert set(queried) == set(printed), name
        declared = set(re.findall(r"^(?:(?:omit|set_option) [^\n]+? in )?(?:@\[[^\]\n]+\]\s+)*(?:private )?(?:theorem|lemma) ([\w.]+)",text,re.M))
        # A namespace may expose a theorem and a nested theorem with the same last identifier.
        # Match the most specific declared suffix, then require a bijection.
        if name=="Main_ForestArchivePackedBook":
            definitions=set(re.findall(r"^def (\w+)",text,re.M))
            assert definitions=={"ordinaryBook","oneJoint"}
            declared.update(definitions)
        if re.fullmatch(r"Main_ControlIntervalsGraph0[0-7]",name):
            definitions=set(re.findall(r"^def (\w+)",text,re.M))
            assert definitions=={"book","maskValues","uValues","fValues","colValues","dgValues","priceValues","vSumValues","errsValues"},name
            declared.add("book")
        if name in site_reader_definitions:
            assigned=site_reader_definitions[name]
            assert assigned <= set(re.findall(r"^def (\w+)",text,re.M))
            declared.update(assigned)
        owners = {}
        for qualified in printed:
            candidates = [d for d in declared if qualified.endswith("."+d)]
            assert candidates, (name, qualified)
            owners[qualified] = max(candidates, key=len)
        assert len(owners)==len(declared) and set(owners.values())==declared, (name, owners, declared)
        sites = []
        if "native_decide" in text:
            declarations = re.finditer(r"^theorem (\w+)([^\n]*(?:\n[ \t]+[^\n]*)*)",text,re.M)
            for entry in declarations:
                if re.search(r":=\s*by[ \t]+native_decide[ \t]*(?:\n|$)",entry[2]):
                    sites.append(entry[1])
        assert text.count("native_decide") == len(sites), name
        expected_site = {"Inertia_PivotCensus":"exact_pivots", "Main_PolicyArchivedBill":"tree_bill_pass", **dict.fromkeys(COLOUR_TABLES,"verified"), **{"Main_PolicyWitness"+k:"bill" for k in SIGNED_WITNESSES}}.get(name)
        if name in panel_decls:
            expected_site=panel_decls[name].rsplit(".",1)[1]
        allowed=[d.rsplit(".",1)[-1] for d in row_sites[name]] if name in row_sites else ([expected_site] if expected_site else [])
        assert sites==allowed,(name,sites,allowed)
        for declaration, listing in printed.items():
            trust = {s.strip() for s in listing.split(",") if s.strip()}
            extra = trust - STANDARD
            assert extra == ({"Lean.ofReduceBool"} if declaration in expected_compiled else set()), declaration
            if extra:
                observed_compiled.add(declaration)
        if name == "Inertia_PivotCensus":
            assert rec["seconds"] < 45, rec["seconds"]
        new[name] = dict(rec, receipt_sha256=sha(receipt), declarations=sorted(printed))
    rebuilt = read(OUT/"build/lean-rebuild.json")
    assert not rebuilt["errors"] and set(rebuilt["verified"]) == set(new), "Incomplete serial rebuild"
    for name, (source_hash,deps) in rebuilt["verified"].items():
        assert source_hash == new[name]["source"] and all(new[k]["olean"]==v for k,v in deps.items()), name
    from lean_legacy_replay import certificate as compared_legacy
    for note in (OUT/"build/lean-legacy-replay").glob("*.independent.json"):
        module=note.name.removesuffix(".independent.json")
        assert module in new and compared_legacy(module,rebuilt["verified"][module]),module
    assert observed_compiled == expected_compiled, expected_compiled ^ observed_compiled
    targets = []
    for doc, rel in DOCS.items():
        for language in ("en","es"):
            targets.append(OUT/rel/language/(doc+"_"+language+".pdf"))
        targets.append(OUT/rel/"en"/("arxiv_"+doc+"_en_source.tar.gz"))
    env = OUT/"build/measure_env"
    restored = read(OUT/"build/measure_environment.json")
    overlay = read(env/"overlay.json")
    assert all(restored[key] == value for key, value in overlay.items())
    assert restored["commit"] == "308445d7985027f538e281e18df29ca16ede2ba3"
    assert restored["lake_manifest_sha256"] == sha(SP/"r3_mathlib/lake-manifest.json")
    for file, key in [("sources.json", "source_manifest_sha256"), ("closure.json","closure_sha256"),
                      ("archive-receipts.json","archive_receipts_sha256"), ("object-receipts.json","object_receipts_sha256"),
                      ("measure_library.sqfs","image_sha256")]:
        assert sha(env/file) == restored[key], file
    assert sha(SP/"r3_cache/r3_library.sqfs") == restored["historical_image_sha256"]
    objects = read(env/"object-receipts.json")
    assert len(objects) == restored["modules"] == restored["new_objects"] + restored["identical_historical_objects"]
    assert sum(o["historical_binary_identical"] for o in objects.values()) == restored["identical_historical_objects"]
    assert restored["smoke_receipt_sha256"] == new["Rigidity_Fubini"]["receipt_sha256"]
    imported = [name for run in restored["probes"] for name in run["historical"]]
    assert sorted(imported) == sorted(archived)
    assert all(0 < run["elapsed_seconds"] < 60 and "sorryAx" not in run["output"] and
               "SparseHalfSuite.Graphon.zero_sections' depends on axioms" in run["output"] for run in restored["probes"])
    evidence = ["lean_suite/COBERTURA.md", "lean_suite/ENTORNO_MEDIBLE.md", "build/measure-resolution.json","build/measure_environment.json",
                "build/measure_env/overlay.json","tools/measure_dependencies.py","tools/measure_hash.lean",
                "tools/measure_hash.sh","tools/extract_measure.py","tools/extract_measure.sh",
                "tools/measure_compatibility.py","lean_suite/compile_private.sh"]
    supplementary = OUT / "build/measure_separability"
    receipt = read(supplementary/"receipt.json")
    assert receipt["commit"] == restored["commit"]
    assert receipt["base_closure_sha256"] == restored["closure_sha256"]
    assert receipt["image_sha256"] == sha(supplementary/"supplement.sqfs")
    from hashlib import sha256
    from measure_dependencies import verified_source
    closure = set(read(env/"closure.json"))
    assert set(receipt["records"]) == {"Mathlib.MeasureTheory."+name for name in
                                     ("SetSemiring","SetAlgebra","Measure.SeparableMeasure")}
    for name, row in receipt["records"].items():
        rel = Path(*name.split("."))
        assert set(row["imports"]).issubset(closure), name
        assert sha256(verified_source(SP/"r3_mathlib"/rel.with_suffix(".lean"),row["blob"]).encode()).hexdigest() == row["source_sha256"]
        assert sha(supplementary/row["archive"]) == row["archive_sha256"]
        assert sha(supplementary/"stage/.lake/build/lib/lean"/rel.with_suffix(".olean")) == row["olean_sha256"]
        closure.add(name)
    evidence += ["tools/measure_separability.py","build/measure_separability/receipt.json",
                 "tools/pdf_coverage.py","build/pdf-coverage.json","tools/catalogue_coverage.py","build/catalogue-reconciliation.json","tools/catalogue_acceptance.py","build/catalogue-acceptance.json",
                 "tools/catalogue_monograph_concordance.py","build/catalogue-monograph-concordance.json",
                 "tools/catalogue_scoped_mechanisms.py","build/catalogue-scoped-mechanisms.json",
                 "build/lean-rebuild.json","tools/rebuild_lean.py","lean_suite/serial_slot.py"]
    guards = {"construcción del núcleo bipartito":("Main_RegionalBipartite","peeled_bipartite"),
              "cotas con tope de grado":("Main_RegionalGuards","regional_bounds"),
              "exclusión sin tope de grado":("Main_RegionalUnconditional","exclusion_from_regional_tests"),
              "presupuestos suficientes":("Main_RegionalExclusions","sufficient_budgets")}
    for mod, dec in guards.values():
        assert any(n.endswith("."+dec) for n in new[mod]["declarations"])
    rigidity = {"1.1": ("Rigidity_GraphonRepresentatives", "unit_interval_equality_ae"),
                "5.1-finito": ("Rigidity_IndependenceWindow", "independence_window_at_two_fifths"),
                "5.1": ("Rigidity_GraphonSameWindow","same_independence_window"),
                "6.2-cociente": ("Rigidity_KernelQuotient","zero_defect_quotient"),
                "6.2-ventana": ("Rigidity_KernelDefectWindow","small_defect_window"),
                "6.2-Clebsch": ("Rigidity_KernelDefectWindow","small_clebsch_defect")}
    for module, declaration in rigidity.values():
        assert "SparseHalfSuite.Graphon." + declaration in new[module]["declarations"]
    from colored_receipt_boxes import run as check_colored_boxes
    receipts = check_colored_boxes()
    for group in receipts["groups"]:
        record = new[group["module"]]
        assert group["source_sha256"] == record["source"]
        assert any(n.endswith(".strict_receipts") for n in record["declarations"])
        expected_chunks = (len(group["ordered_leaf_ids"])+23)//24
        assert sum(n.endswith("_included") for n in record["declarations"]) == expected_chunks
    from colored_type_tables import generate as check_type_tables
    from subprocess import run
    replay = OUT/"tools/colored_dual_vectors.py"
    run([str(OUT.parent/"nexus_bound/.venv/Scripts/python.exe"),"-B",str(replay)],
        cwd=OUT, check=True, stdout=-1, timeout=60)
    per_type = check_type_tables()
    for module, data in per_type.items():
        rec = new[module]
        assert rec["source"] == data["sha256"]
        assert {n.split(".")[-1] for n in rec["declarations"]} == set(data["declarations"])
        assert "depends on axioms:" not in rec["output"]
    analytic = {
        "Main_HistoricalAtomFibre":["heavy_atom","heavy_fibre"],
        "Rigidity_HexagonBound":["saturated_cycle_cost","first_catalogue_cost"], "Rigidity_HexagonTwoWitness":["two_opposite_cost"], "Rigidity_OccurrenceCensus":["twelve_occurrence_cost"], "Rigidity_OccurrenceBound":["six_occurrence_cost","finite_regular_cost"], "Rigidity_OccurrenceGraphon":["third_cost","positive_surplus_cost"],
        "Rigidity_HexagonThree":["excludes_three"], "Rigidity_HexagonSingleWitness":["single_opposite_cost"], "Rigidity_HexagonEdgeBudget":["edge_budget"],
        "Rigidity_HexagonBlock":["local_block","core_maximum"],
        "Rigidity_SecondExclusive":["exclusive_witness","saturated_second_cost"], "Rigidity_SecondWitness":["residual_cost","chart_in_graph"],
        "Rigidity_SecondHand":["residual_half"], "Rigidity_SecondMass":["equal_exclusive_shores"], "Rigidity_SecondHubBudget":["hub_half_blocks"],
        "Rigidity_SecondSignature":["opposite_rows"], "Rigidity_KonigTwoBlocks":["two_active_blocks"], "Rigidity_KonigSignatures":["opposite_signatures"],
        "Main_OptimalFace":["optimal_half_convex_hull","boundary_optimum"], "Main_CutBoundary":["minimum_iff_boundary","exact_cut_gain"],
        "Main_FractionalCut":["round_fractional_cut","fractional_crossing","complementary_cut_balance"],
        "Main_RestorationPair":["anchored_complement"],
        "Main_RestorationScale":["homothetic_residual"],
        "Main_RestorationPentagon":["pentagon_restoration_control"],
        "Main_ForestGraphTerminal":["graph_dual_leaf","graph_direct_leaf","graph_joint_leaf"],
        "Main_ForestUniformPurity":["uniform_root_purity"],
        "Main_ForestPolynomialReader":["polynomial_row_sound"],
        "Main_ForestMixedCertificates":["recorded_terminal_sound","recorded_forest"],
        "Main_ForestBandCertificates":["band_terminal_sound","recorded_displaced_forest"],"Main_PolicyDecoyGraphs":["six_openings"],"Main_PolicyDecoyFamily":["detached_masses","separated_terminal_costs"],
        "Main_PolicyAcceptedFull":["accepted_full_mode"], "Main_PolicyAcceptedTangent":["accepted_tangent_mode"],
        "Main_PolicyFourGreedy":[f"{j}_greedy_cost" for j in ("first","second","third","fourth")],
        "Main_PolicyMartingaleModes":["archived_modal_barrier","modal_mean"], "Main_PolicyCorrectedMode":["corrected_spectral_mode"],
        "Main_PolicyCorrectedGroetzsch":["groetzsch_corrected_cost"], "Main_PolicySignedMinima":SIGNED_MINIMA,
        "Rigidity_PatternAtom":["zero_surplus_hexagon"], "Rigidity_PatternBalancedStructure":["zero_surplus_order"],
        "Rigidity_ThirdConstants":["third_stability_constants"],"Rigidity_ThirdSampling":["regular_third_graphon","unrestricted_third_window"],"Rigidity_FiniteThirdWindow":["finite_third_window"],"Rigidity_FiniteCoverBound":["finite_marked_cost","finite_marked_window"], "Rigidity_ThreeExteriorColours":["three_exterior_colours"], "Rigidity_AtomHexagon":["tied_atom_hexagon"], "Rigidity_ScoreAtom":["band_atom_half"],
        "Main_PolicyLobeHub":["hub_lobe_concentration"], "Main_PolicyHybridWalk":["hybrid_cost"], "Main_PolicyWitnessGraphs":["one_opening_graph","two_opening_graph"],
        "Main_PolicyTreeUniversal":["all_tree_means"], "Main_PolicyPhysicalCurvature":["normalized_discount"],
        "Main_PolicyPhysicalMedian":["actual_median"], "Main_PolicyMinimumLeaf":["two_leaf_costs"],
        "Main_PolicyGreedyWalk":["accepted_policy_cost","cheaper_walk"], "Main_PolicyFlatTie":["flat_energy_constant"],
        "Main_PolicyLeastMode":["least_certified_mode"], "Main_PolicyRealDirection":["real_direction_exists"],
        "Main_ForestGlobalReader":["joint_forest_closed_simplex"],
        "Main_ShoreCalculusBridge":["finite_graph_from_joint_cover"],
        "Main_ForestOuterAccepted":["all_excluded","physical_exclusion"],
        "Main_ForestPureAccepted":["all_excluded","physical_exclusion"],
        "Main_ForestBoxDual":["two_forest_observables"],
        "Main_ForestMomentTerminal":["moment_terminal"],
        "Main_ForestDirectPhysical":["direct_moment_necessities"],
        "Main_ColoredArithmetic":["table_ceiling"],
        "Main_ColoredBatch":["covers_points","transfer_regional_enclosure"],
        "Main_ColoredPermutations":["expectation_symmetrize","orbit_row_expectation"],
        "Main_ColoredFlip":["secondary_local_rows"],
        "Main_ColoredProportional":["proportional_rows"],
        "Main_ColoredCenteredRows":["centered_purchase_rows"],
        "Main_ConvexEnvelope":["residual_tangent","convex_residual_budget"],
        "Main_ConvexCut":["physical_convex_budget"],
        "Main_CubicKernel":["kernel_quota_law"],
        "Main_CubicClones":["integer_parts","weighted_parts"],
        "Main_CubicUniversal":["centered_cubic"],
        "Main_CubicPurchase":["shore_law"],
        "Main_CubicDenseHalf":["dense_half"],
        "Main_ColoredCubicRows":["cubic_rows"],
        "Main_ColoredGeoProducts":["physical_product_rows","product_row_nonnegative"],"Main_ColoredGeoOrbit":["geometric_orbit_average"],
        "Main_SignatureRealWeights":["matching_graph","matching_capacity","cost_and_mass","unique_reference_mass","irrational_cell_mass"],
        "Inertia_BalancedOptima":["balanced_optima"], "Inertia_SparseBalanceLaw":["sparse_optimal_slack"], "Inertia_OptimalSlackLaw":["optimal_slack_law"],
        "Inertia_SlackBalance":["balanced_field_identity"],"Inertia_SlackBranch":["branch_energy_polynomial"],"Inertia_ThresholdSlack":["legal_threshold_exists","slack_payment"],"Inertia_ExtremeLabels":["extreme_branch_label"],
        "Main_ForestExtendedBand":["extended_band_forest"],"Main_ForestDirectRoof":["direct_envelope_sound","direct_moment_enclosed"],
        "Main_ForestPanelReader":["panel_charge_mono","rational_degree_grid"],"Main_ForestPanelParameters":["panel_base_mean","panel_tip_cast","panel_signed_mean"],
        "Main_ColoredSquareFlags":["observed_flag_square","order_six_squares"],"Main_ColoredSquareSamples":["split_sample_average","rooted_flag_square"],
        "Main_ColoredMarkedRows":["physical_marked_rows"],"Main_ColoredMarkedLaw":["marked_feature_transfer","majority_independent"],"Main_ColoredSaturatedRows":["saturated_rows"], "Main_ColoredPurchaseRows":["paired_purchase_rows"],
        "Main_ColoredCycleRows":["physical_cycle_rows"],"Main_ColoredRootRows":["rooted_swap","ordered_root_rows"],"Main_ColoredFeatureOrbit":["feature_transfer"],
        "Main_ForestPanelDivision":["signed_panel_bound","equal_panel_cover"],"Main_ForestRationalPanel":["rational_panel_terminal"],
        "Main_CubicScalar":["short_interval","middle_interval","lowDensity_interval","highDensity_interval"],
        "Main_ForestCentered":["centered_residual"],
        "Main_ForestCovarianceGuard":["physical_covariance_guard"],
        "Main_DiscreteCompletion": ["even_ordinary_optimum", "discrete_completion_proved"],
        "Main_RegionalUnconditional": ["independence_window_from_edit_neighbourhoods"],
        "Rigidity_ThirdCompletion":["maximal_extension_edges","finite_extension_bounds"],
        "Rigidity_FiniteMarkedLimit":["finite_marked_limit","finite_three_colour_window"],
        "Rigidity_VegaPublished":["published_core_transfer","published_vega"],
        "Rigidity_PatternFiniteWitness":["finite_pattern_witness"],
        "Rigidity_OccurrenceClass":["finite_occurrence_witness","incompatible_regulator"],
        "Rigidity_OccurrenceColour":["occurrence_colouring","coloured_cost"],
        "Rigidity_ChvatalBound":["weighted_chvatal"],
        "Rigidity_SupportAccepted":["active_realizes","support_classification","viable_card"],
        "Rigidity_SupportOrbits":["reduce_to_seven"],
        "Rigidity_ChvatalCoreBound":["base_orbit"],
        "Rigidity_ChvatalOccurrence":["occurrence_bound"],
        "Rigidity_ChvatalInduced":["induced_cost"],
        "Rigidity_HexagonReduction":["regular_six_witness"],
        "Rigidity_HexagonColour":["zero_opposites","cost"],
        "Rigidity_FiniteColourCost":["finite_regular_colour"],
        "Main_AffineCutPhysical":["affine_cut"],
        "Rigidity_ChvatalSupports":["cost_all_supports"],
        "Rigidity_PairedBound":["paired_orbit"],
        "Rigidity_PairedFace":["face_orbit"],
        "Rigidity_Tetra9Certified":["certified_orbit"],
        "Rigidity_Tetra13Certified":["certified_orbit"],
        "Rigidity_ChvatalLine27Hand":["orbit_cost"],
        "Rigidity_ChvatalLine54Hand":["orbit_cost"],
        "Rigidity_SupportAlternative":["strict_deficit_excludes","positive_primal_realizes"],
        "Rigidity_PatternPatchCases":["positive_pattern_step"],
        "Rigidity_PatternBalanced":["balanced_exterior"],
        "Rigidity_PatternBudget":["finite_hub_budget"],
        "Rigidity_PatternExhaustion":["hub_pair_exhaustion"],
        "Main_WithdrawalShore":["withdrawal_on_capacity"],
        "Main_IncidenceCut":["incidence_fubini","incidence_secant","physical_incidence"],
        "Rigidity_VegaPaired":["paired_frame"],
        "Rigidity_ColourPrefix":["prefix_rectangle"],
        "Rigidity_ColourSmallAtoms":["three_colour_atom_cap","three_colour_small_atoms"],
        "Rigidity_ColourAtomRoots":["atom_nonedge_roots"],
        "Rigidity_ColourHeavyAtom":["regular_three_colour_half"],
        "Rigidity_ColourDegrees":["three_colour_masses","three_colour_degrees","oriented_colour_edge"],
        "Rigidity_ColourOrder":["oriented_colour_order"],
        "Rigidity_ColourLaw":["equal_colour_slices"],
        "Rigidity_ColourAtomMass":["tied_colour_half_mass"],
        "Rigidity_ThirdMaximalRows":["maximum_set_dominates","maximal_row_neighbours"],
        "Rigidity_ThirdMultiplicity":["finite_cover_limit"],
        "Rigidity_ThirdCompact": ["third_limit_witness"],
        "Main_ForestCoordinates": ["independence_envelope", "shore_envelope"],
        "Main_SmallCutPhysical": ["one_twenty_fifth_cut", "small_cut_stability"],
        "Main_ForestRoots": ["forest_root_of_violator"],
        "Main_DensityBoundary": ["edge_distribution", "density_cut_bounds"],
        "Main_ForestTilt": ["tilted_density", "tilted_cap"],
        "Main_ForestQuadratic": ["quadratic_tail_encloses", "enclosed_negative_moment"],
        "Main_ForestReducedCut": ["reduced_price_on_cut"],
        "Main_ForestNeighbourGuard": ["neighbourhood_guard"],
        "Main_ForestCovariance": ["covariance_ceiling"],
        "Main_ForestSquaredMoments": ["squared_purchase_bounds"],
        "Main_ForestResidual": ["uncovered_energy", "mean_uncovered", "select_residual_ratio"],
        "Main_ForestDefect": ["crossing_defect_budget"],
        "Main_ForestSiteLaw": ["shore_moment_guards"],
        "Main_InducedDensityCut": ["secondary_shore_cut"],
        "Main_ColoredDual": ["rational_block", "dual_fibre_test"],
        "Main_ColoredPairs": ["pair_observables", "disjoint_pair_localizer"],
        "Main_ColoredReferenceOrbit":["anchored_orbit_rows"],"Main_ColoredCubicOrbit":["unmarked_cubic_rows"],
        "Main_ForestDirectSplit":["split_panel_terminal"], "Main_ForestSplitDecode":["decoded_split_table"],
        "Main_SignatureSelectors":["zero_references","refine_references","separating_references"],"Main_SignatureClones":["clone_invariance","twin_saturation"],
        "Inertia_HeavyCover":["heavy_independent_cover"],"Main_ColoredWedgeBoxes":["physical_wedge_rows"],
        "Main_ColoredAnchoredHalf":["scaled_profile_cost","root_half_row"],"Main_ColoredRootMenu":["menu_capacity","rooted_background"],
        "Main_ColoredUpwardRounding":["upward_quotient","upward_sum"],
        "Main_ColoredFlagCuts":["deterministic_flags","edge_split_flags"],"Main_ColoredFullPrice":["simultaneous_dual_price"],
        "Main_ColoredSimultaneousLaw":["simultaneous_tables"],"Main_ColoredIndependentCover":["independent_draw_cover"],
        "Main_ColoredMenuInterpolation":["interpolated_bill"],"Main_ColoredAnchoredMenuRows":["anchored_menu_rows"],
        "Main_ColoredPrimaryQuota":["primary_quota","flagged_primary_quota"],"Main_ColoredProjectionPrices":["joint_projection_bound"],
        "Main_ForestArchivedDual":["archived_duals_sound","archived_joint_terminal"],
        "Main_ForestDegreeCoefficients":["intercept_coefficients","slope_coefficients","purchase_cubic_coefficients"],
        "Main_ForestDegreePrices":["scalar_degree_tests","degree_receipt_of_tests"],
        "Main_ForestNumericWitness":["numeric_leaf_sound"],"Main_ForestNumericBridge":["numeric_tree_sound","numeric_forest_band","numeric_forest_margin"],
        "Main_ColoredPureClamp":["quadratic_peak","pure_price_criterion","improved_shore_floor"],
        "Main_ColoredShoreBounds":["colored_shore_bounds"],"Main_ColoredCostBounds":["colored_cost_bounds"],
        "Main_ColoredParameterRows":["ordered_shores","colored_parameter_rows","parameter_linear_form"],"Main_ColoredScalarRecord":["CutPrices.physical"],
        "Main_ColoredMeanDegrees":["cut_degree_prices","normalized_degree_prices"],"Main_ColoredSignedPrices":["scalar_sign_expansion","scalar_sign_nonnegative"],
        "Main_ColoredArchivedPrices":["archived_scalar_prices"],"Main_ColoredPhysicalPrices":["archived_flag_prices","cut_pair_coordinates"],
        "Main_ForestCenteredCoordinates":["right_shore_energy","raw_observes"],
        "Main_ForestCenteredSlab":["raw_bounds","raw_hinge"],"Main_ForestCenteredRule":["raw_rule_sound"],
        "Main_ForestCenteredTerminal":["raw_grid_receipt","raw_terminal_sound"],
        "Main_ForestArchivedDegreeTerminal":["archived_terminal_sound"],"Main_ForestJointDecode":["decoded_joint_table"],
        "Main_ColoredTriangularBlocks":["packed_block_price"],"Main_ColoredFlagContraction":["orbit_gram_price"],
        "Main_ColoredCollectedWeights":["collected_rounding"],
        "Inertia_InteractionTriangle":["positive_interaction_triangle"],"Inertia_InteractionPayment":["interaction_fills"],
        "Inertia_UpperPrice":["upper_slack_positive","covering_pair_complements"],"Inertia_UpperBranch":["upper_direction"],
        "Inertia_UpperLaw":["upper_price_law","covers_all_sites"],"Inertia_SupportPrice":["selected_degree_price"],
        "Main_SignatureCells":["cell_cost","positive_bit_independent"],"Main_SignatureQuadratic":["rational_quadratic_choice"],
        "Main_ColoredFlagGeometry":["marked_last_site","localized_site_rows","localized_geo_row"],
        "Main_ColoredRootCut":["edge_colour_cost","ordinary_colour_cost"],"Main_ColoredPairPrices":["flagged_cut_row"],
        "Main_ColoredAuxiliaryCubic":["secondary_cubic_rows"],"Main_ColoredAuxiliaryOrbits":["physical_core_mask","auxiliary_orbit_law","legal_aux_observation"],
        "Main_ColoredSecondaryPurchase":["secondary_purchase_rows"],"Main_ColoredProjectionLaw":["six_five_four_marginals"],
        "Main_ForestDirectRows":["direct_row_covers"],"Main_ForestDirectTerminal":["direct_panel_terminal"],"Main_ForestDirectDecode":["decoded_direct_rows"],
        "Main_ColoredPentagon": ["heavy_has_no_pentagon"],
        "Rigidity_ThirdIndependence": ["third_alpha_estimate", "third_alpha_limit"],
        "Main_FlagMassFamilies": ["eight_purchases"],
        "Main_FlagMassCell": ["mass_cell"],
        "Inertia_PetersenCompletion": ["complete_panels","composed_centered"],
        "Inertia_PetersenQuotient": ["completed_quotient_half","completed_centered"],
        "Inertia_PetersenStarHalf": ["star_half"],
        "Inertia_PetersenHands": ["hand_table", "hand_center", "hand_internal"],
        "Inertia_StrictHall":["strict_hall"],
        "Inertia_WeightedHall":["weighted_hall"],
        "Inertia_TransportHall":["real_hall","symmetric_real_transport"],
        "Inertia_MinimumTransport":["minimum_transport"],
        "Rigidity_KonigDual":["weighted_konig"],
        "Rigidity_KonigCentre":["maximum_neighbour_transport","replace_neighbourhood"],
        "Rigidity_KonigOpposite":["opposite_block_budget"],
        "Main_PolicyProgramMode":["full_program_mode"], "Main_PolicyProgramTangent":["tangent_program_mode"],
        "Main_PolicyPhysicalMode":["full_mode_enclosure","tangent_mode_enclosure"],
        "Main_PolicyMachineMode":["machine_mode"],
        "Main_PolicyCertifiedRadius":["enclose_mode","nonzero_padded_mode"],
        "Main_PolicyProgram":["direction_program"],
    }
    for module, names in analytic.items():
        assert all(any(name.endswith("."+target) for name in new[module]["declarations"])
                   for target in names), module
    from third_catalogue import replay
    from third_colour_tables import render as colour_sources
    third=replay()
    from incidence_box import replay as incidence_replay
    assert incidence_replay()==read(OUT/"build/incidence-box.json")
    evidence.extend(["tools/incidence_box.py","build/incidence-box.json"])
    from third_tetrahedra import replay as tetra_replay
    assert tetra_replay()==read(OUT/"build/third-tetrahedra.json")
    evidence.extend(["tools/third_tetrahedra.py","build/third-tetrahedra.json"])
    from third_support_tables import render as support_sources
    from third_support_chain import render as support_chain
    from third_orbit_tables import render as orbit_sources
    from third_lines import render as line_sources
    from third_capacity import render as capacity_sources
    from third_pairs import render as pair_sources
    from third_hexagon import render as hexagon_sources
    from third_second import render as second_sources
    from third_second_exclusive import render as exclusive_sources
    evidence.extend(["tools/third_hexagon.py","tools/third_second.py","tools/third_second_exclusive.py"])
    for lang in ("en","es"):
        assert read(OUT/"companions/companion_02_rigidity"/lang/"anc/second-patterns.json")==exclusive_sources(annex=True)
    from third_tree_lean import render as tree_sources
    evidence.extend(["tools/third_capacity.py","tools/third_pairs.py","tools/third_tree_lean.py"])
    for generator in (support_sources,support_chain,orbit_sources,line_sources,
                      capacity_sources,pair_sources,hexagon_sources,second_sources,exclusive_sources,lambda: tree_sources(9),lambda: tree_sources(13)):
        for mod,source in generator().items():
            assert (base/(mod+".lean")).read_text(encoding="utf-8")==source and mod in new,mod
    evidence.extend(["tools/third_support_tables.py","tools/third_support_chain.py","tools/third_orbit_tables.py","tools/third_lines.py"])
    assert third==read(OUT/"build/third-catalogue.json")
    for mod,source in colour_sources().items():
        assert (base/(mod+".lean")).read_text(encoding="utf-8")==source and mod in COLOUR_TABLES
    evidence.extend(["build/third-catalogue.json","tools/third_catalogue.py","tools/third_colour_tables.py"])
    from forest_guard_boxes import read_boxes, pure_box
    from forest_guard_tables import generate as guard_tables
    from fractions import Fraction
    certificate_groups = {}
    for family,is_pure in (("guard",False),("pure",True)):
        source = OUT / f"build/forest-{family}-boxes.json"
        sealed = OUT / f"build/forest-{family}-groups.json"
        original = read_boxes({"momento_puro"},pure_box) if is_pure else read_boxes()
        assert original == read(source)
        enclosing = read(sealed)
        assert enclosing["certificate_sha256"]==original["certificate_sha256"] and enclosing["geometry_sha256"]==sha(source)
        members = {r["event"]:r for r in original["rows"]}
        matches = set()
        for row in enclosing["groups"]:
            intervals = [(Fraction(a),Fraction(b)) for a,b in row["box"]]
            for event in row["events"]:
                assert event not in matches and event in members
                matches.add(event)
                assert all(a<=Fraction(x)<=Fraction(y)<=b for (a,b),(x,y) in zip(intervals,members[event]["box"]))
        assert matches==set(members)
        for mod,table in guard_tables(False,is_pure).items():
            assert table["source_sha256"]==new[mod]["source"] and set(table["declarations"])==set(new[mod]["declarations"])
        certificate_groups[family]={"leaves":len(matches),"boxes":len(enclosing["groups"]),"original_leaf_tags":original["accepted"]}
        evidence.extend([str(source.relative_to(OUT)),str(sealed.relative_to(OUT))])
    from forest_neighbour_audit import validate as neighbour_audit
    certificate_groups['neighbour']=neighbour_audit(new)
    from forest_inherited_tables import validate as inherited_audit
    certificate_groups['inherited']=inherited_audit(new)
    evidence.extend(['build/forest-inherited-geometry.json','tools/forest_inherited_geometry.py','tools/forest_inherited_tables.py'])
    evidence.extend(['build/forest-neighbour-boxes.json','build/forest-neighbour-groups.json','tools/forest_neighbour_audit.py','tools/forest_neighbour_boxes.py','tools/forest_neighbour_groups.py','tools/forest_neighbour_tables.py'])
    arithmetic = read(OUT/"build/forest-arithmetic-provenance.json")
    for record in arithmetic.values():
        reference=(OUT/record["original"]).resolve()
        assert reference.is_relative_to((OUT.parent/".aporithm/research/PAPER_FORMALIZACION_ERDOS128/lean4/Erdos128").resolve())
        assert record["source_sha256"]==sha(reference)
        assert set(record["declarations"])==set(new[record["new_module"]]["declarations"])
    graph_objects = read(OUT/"build/graph_objects/receipt.json")
    assert graph_objects["commit"]==read(OUT/"build/measure_environment.json")["commit"] and graph_objects["root"]=="Mathlib.Combinatorics.SimpleGraph.Basic"
    assert sha(OUT/"build/graph_objects/supplement.sqfs")==graph_objects["image_sha256"]
    evidence.extend(["build/forest-arithmetic-provenance.json","tools/forest_guard_boxes.py","tools/forest_guard_groups.py",
                     "tools/forest_guard_tables.py","build/graph_objects/receipt.json"])
    historical=read(OUT/"build/catalogue-reconciliation.json")
    from catalogue_acceptance import verified as verified_catalogue
    documentary_catalogue = verified_catalogue(historical)
    from forest_extra_tables import validate as audit_extra_pure
    certificate_groups["supplemental"]=audit_extra_pure(new)
    evidence.extend(["tools/forest_extra_pure.py","tools/forest_extra_tables.py","build/forest-extra-pure.json"])
    from forest_direct_packed import validate as audit_direct_panels
    direct=certificate_groups["direct_panels"]=audit_direct_panels(new)
    assert (direct["leaves"],direct["boxes"],direct["panels"])==(18897,16632,574409)
    evidence.extend(["tools/forest_direct_batches.py","tools/forest_direct_packed.py","tools/forest_direct_tables.py",
                     "tools/forest_direct_data.py","tools/forest_direct_certificates.py","tools/forest_supplemental_neighbours.py"])
    evidence.extend(p.relative_to(OUT).as_posix() for p in sorted((OUT/"build/forest-direct-batches").glob("*.json")))
    from forest_subdivision_tables import validate as audit_subdivision
    subdiv=certificate_groups["split_direct_panels"]=audit_subdivision(new)
    assert (subdiv["leaves"],subdiv["terminal_boxes"],subdiv["panels"])==(13130,43472,2426404)
    evidence.extend(["tools/forest_subdivision_tables.py","tools/forest_subdivision_batches.py","tools/forest_direct_subdivision.py"])
    evidence.extend(p.relative_to(OUT).as_posix() for p in sorted((OUT/"build/forest-direct-subdivision").glob("*.json")))
    from signature_certificate import PIN,PRIMARY,OUTPUT
    selector=read(OUTPUT)
    assert sha(PRIMARY/"certificado.py")==selector["source_sha256"]==PIN
    assert sha(PRIMARY/"AUDITORIA.md")==selector["archived_audit_sha256"]
    assert selector["minima"]==["77/3042","5/224","27/1250","1319/61250"] and selector["quotient_keys"]==11
    evidence.extend(["tools/signature_certificate.py","build/signature-selectors.json","text/main_signatures.dual"])
    from forest_joint_coverage import summary as joint_summary
    joint=joint_summary()
    assert joint==read(OUT/"build/forest-joint-coverage.json")
    certificate_groups["archived_joint_single"]=joint["single"]
    certificate_groups["archived_joint_batches"]=joint["packed"]
    certificate_groups["correlated_moments"]=joint["correlated"]
    for category in ("direct_correlated","clipped_historical","clipped_joint","clipped_joint_hulls","shared_centered_hulls","last_centered_rows","direct_remaining_rows"):
        certificate_groups[category]=joint[category]
    certificate_groups["compiled_joint_rows"]=joint["compiled_joint_rows"]
    evidence.extend(["tools/forest_native_register.py","tools/forest_native_batches.py","build/joint-native/verified-events.json","build/joint-native/build-manifest.json",
        "tools/forest_joint_hull_delivery.py","tools/forest_joint_hulls.py","tools/forest_dense_hulls.py","tools/forest_direct_cor_register.py"])
    from forest_archive_shape import shape
    from forest_lower_instance import instantiate
    topology_src,topology=shape()
    lower_src,lower=instantiate()
    assert topology==read(OUT/"build/forest-archive-shape.json") and lower==read(OUT/"build/forest-lower-root.json")
    assert (OUT/"lean_suite/Main_ForestArchiveInstance.lean").read_bytes()==topology_src.encode()
    assert (OUT/"lean_suite/Main_ForestArchiveLower.lean").read_bytes()==lower_src.encode()
    evidence.extend(["tools/forest_archive_shape.py","tools/forest_lower_instance.py","build/forest-archive-shape.json",
                     "build/forest-lower-root.json","build/forest-direct-cor-smallroot-map.json",
                     "tools/forest_direct_cor_delivery.py","tools/forest_direct_cor_treereceipts.py",
                     "tools/forest_joint_clip_delivery.py","tools/forest_joint_clip_production.py","build/forest-priority-baseline.json"])
    evidence.extend(["tools/forest_correlated_tables.py","tools/forest_correlated_panels.py"])
    evidence.extend(f"build/forest-joint-correlated/{n}.json" for n in joint["correlated"]["events"])
    evidence.extend(["tools/forest_joint_coverage.py","tools/forest_joint_tables.py","tools/forest_joint_panels.py",
                     "tools/forest_joint_batches.py","tools/forest_joint_packed.py","build/forest-joint-coverage.json"])
    evidence.extend(p.relative_to(OUT).as_posix() for p in (OUT/"build/forest-joint-pilot").glob("*.json"))
    evidence.extend(f"build/forest-joint-blocks/{i:04}.json" for i in joint["packed"]["blocks"])
    accounted=sum(group["leaves"] for group in certificate_groups.values())
    assert accounted==joint["total_distinct"]
    from forest_joint_scan_receipt import scanned
    scan=scanned()
    assert scan==read(OUT/"build/forest-joint-scan.json")
    evidence.extend(["tools/forest_joint_scan_receipt.py","build/forest-joint-scan.json"])
    from forest_threshold_tables import generate as band_tables
    from forest_neighbour_tables import generate as band_neighbours
    from decoy_witnesses import render as separated_paths
    for module,receipt in band_tables(False).items():
        assert new[module]["source"]==receipt["source"] and set(receipt["declarations"])==set(new[module]["declarations"])
    for module,receipt in band_neighbours(False,band=True).items():
        assert new[module]["source"]==receipt["source_sha256"] and set(receipt["declarations"])==set(new[module]["declarations"])
    for module,source in separated_paths().items():
        assert (OUT/"lean_suite"/(module+".lean")).read_text(encoding="utf8")==source
    inherited=read(OUT/"build/forest-inherited-geometry.json")["witnesses"]
    bound_events={int(re.fullmatch(r".*\.leaf(\d+)_accepted",n).group(1)) for m,r in new.items()
                  if m.startswith("Main_ForestBandForestInheritedRows") for n in r["declarations"]}
    assert bound_events=={r["event"] for r in inherited}
    evidence.extend(["tools/forest_threshold_tables.py","tools/decoy_witnesses.py"])
    from colored_geometry_audit import verify as check_geometric_products
    geometric_products=check_geometric_products()
    assert geometric_products==read(OUT/"build/colored-geometric-orbits.json")
    evidence.extend(["tools/colored_geometry_audit.py","build/colored-geometric-orbits.json"])
    from colored_feature_audit import verify as check_feature_orbits
    feature_orbits=check_feature_orbits()
    assert feature_orbits==read(OUT/"build/colored-feature-orbits.json")
    evidence.extend(["tools/colored_feature_audit.py","build/colored-feature-orbits.json","tools/catalogue_extension_sources.py","tools/catalogue_balance_sources.py","tools/catalogue_forest_aliases.py","tools/catalogue_scoped_queue.py","tools/catalogue_review_records.py","text/balanced_law.dual"])
    from colored_square_audit import verify as check_square_orbits
    square_orbits=check_square_orbits()
    assert square_orbits==read(OUT/"build/colored-square-orbits.json")
    evidence.extend(["tools/colored_square_audit.py","build/colored-square-orbits.json"])
    from colored_projection_audit import verify as verify_projections
    projected=verify_projections()
    assert projected==read(OUT/"build/colored-projection-orbits.json")
    evidence.extend(["tools/colored_projection_audit.py","build/colored-projection-orbits.json"])
    from colored_base_orbits import verify as verify_base
    base_orbits=verify_base()
    assert base_orbits==read(OUT/"build/colored-base-orbits.json") and base_orbits["entries"]==4525059
    evidence.extend(["tools/colored_base_orbits.py","build/colored-base-orbits.json"])
    from forest_archived_duals import audit as inspect_duals
    original_duals=inspect_duals()
    assert original_duals==read(OUT/"build/forest-archived-duals.json")
    evidence.extend(["tools/forest_archived_duals.py","build/forest-archived-duals.json"])
    from colored_recipe_audit import verify as audit_recipes
    recipes=audit_recipes()
    assert recipes==read(OUT/"build/colored-linear-recipes.json") and recipes["nonzero_multipliers"]==76196
    evidence.extend(["tools/colored_recipe_audit.py","build/colored-linear-recipes.json"])
    from colored_scalar_records import receipt as scalar_receipt, lean as render_prices
    scalar=scalar_receipt()
    assert scalar==read(OUT/"build/colored-scalar-records.json")
    assert (len(scalar["records"]),scalar["row_names"],scalar["active"])==(17,15,19584)
    assert (OUT/"lean_suite/Main_ColoredArchivedPrices.lean").read_bytes()==render_prices(scalar).encode()
    evidence.extend(["tools/colored_scalar_records.py","build/colored-scalar-records.json"])
    from colored_physical_register import register as registered
    physical=registered()
    assert physical==read(OUT/"build/colored-physical-register.json") and physical["active"]==76196
    assert sum(map(len,physical["families"].values()))==115 and len(physical["cases"])==17
    evidence.extend(["tools/colored_physical_register.py","build/colored-physical-register.json",
                     "tools/colored_exact_contraction.py","build/colored-exact-contraction/manifest.json"])
    from catalogue_density_certificate import build as density_certificate
    density = density_certificate()
    assert density == read(OUT/"build/catalogue-density-certificate.json")
    from density_purchases_receipt import build as density_purchases
    purchases = density_purchases(density["rational_receipts"],density["archived_interpolation_checker"])
    assert purchases == read(OUT/density["formal_receipt"])
    evidence.extend(["tools/catalogue_density_certificate.py","tools/density_purchases_receipt.py",
                     "tools/density_bernstein.py","build/catalogue-density-certificate.json",density["formal_receipt"]])
    from catalogue_vega_degree import verify_and_export as verify_degree_tables
    degree=verify_degree_tables(write=False)
    from catalogue_degree_lean import verified as verified_degree_lean
    degree_in_lean=verified_degree_lean()
    evidence.extend(["tools/catalogue_checkpoint_remainder.py","tools/catalogue_checkpoint_evidence.py","tools/catalogue_checkpoint_objects.py","build/catalogue-checkpoint-remainder.json","tools/catalogue_parent_proofs.py","build/catalogue-parent-proofs.json","tools/catalogue_scoped_mechanisms.py","build/catalogue-scoped-mechanisms.json","tools/catalogue_vega_degree.py","build/catalogue-vega-degree.json",
                     "main_paper/en/anc/vega-degree.json","main_paper/en/anc/check-degree-profiles.py"])
    assert degree_in_lean["complete_ordinary_criterion"] and degree_in_lean["verified_ordered_polars"]==degree["total_pairs"]==2338
    assert degree_in_lean==read(OUT/"build/catalogue-degree-formal.json")
    evidence.extend(["tools/catalogue_degree_hulls.py","tools/catalogue_degree_lean.py","tools/catalogue_degree_simplexes.py","tools/catalogue_degree_clip_tables.py","build/catalogue-degree-hulls.json","build/catalogue-degree-formal.json"])
    gaps={
        "control_minima":{"exact":62,"interval":8,"scope":"The physical minima and enclosures published in the appendix for all 70 labelled controls."},
        "window_controls":{"inputs":42,"strict":42,"target":31,"scope":"Physical halves on the 42 fixed archival controls, including the corrected residual, with 31 certificate budgets at most 1/50."},
        "centered_census":{"inputs":1703,"scope":"Centered feasible upper trials on the searched instances and matching centered optimum on the uniform hundred-vertex control."},
        "spherical_census":{"archive_entries":1945,"distinct_labelled_normalized":1944,"batches":8,"threshold":"7/100","scope":"The eight archived batches must imply physical sphereValue bounds for the same graph instances."},
        "site_laws":{"expected_site_counts":[7,6,9],"archival_rows":[56,56,57],"deficit":"0","scope":"Three concrete one-site relaxation witnesses and their physical transport cuts, Proposition 3.1."},
        "density_purchases":{"required":density["formal_endpoints"]},
        "nominal_forest":{"total":99075,"linked":accounted,"remaining":99075-accounted},
        "shifted_forest":{"total":99075,"linked":accounted,"remaining":99075-accounted,"verified_interval":["49/2000-2^-40","49/2000"],"threshold":"49/2000-2^-7000000"},
        "six_site_rows":{"required":"Every signed multiplier, Gram block, projected field and strict joint ceiling must exclude the original, physically sampled boxes and both closed quota branches."},
        "catalogue":{"status":"Individual dispositions and bilingual locations require a replay against the original catalogues.",
                     "rows_without_mapping":historical["counts"].get("pendiente de cotejo individual",0)}
    }
    centered_census = None
    if "Main_CenteredCensusBook" in new or (OUT/"build/centered-census-complete.json").is_file():
        assert "Main_CenteredCensusBook" in new and (OUT/"build/centered-census-complete.json").is_file()
        from centered_census_receipt import release as check_centered_census
        centered_census = check_centered_census(new)
        assert centered_census["distinct"]==1703 and centered_census["strict_threshold"]=="7/100"
        assert centered_census["maximum_theorem"]=="SparseHalfSuite.CenteredCensus.enlarged_maximum"
        evidence.extend(["tools/centered_census_tables.py","tools/centered_census_receipt.py",
                         "build/centered-census-tables.json","build/centered-census-complete.json"])
        del gaps["centered_census"]
    physical_census = None
    if "Main_CensusBatches" in new or (OUT/"build/census-physical.json").is_file():
        assert "Main_CensusBatches" in new and (OUT/"build/census-physical.json").is_file()
        from census_physical import release as check_physical_census
        physical_census = check_physical_census(new)
        assert [b["size"] for b in physical_census["ordinary"]["batches"]]==[244]+[243]*7
        assert physical_census["ordinary"]["archive_instances"]==1945 and physical_census["ordinary"]["distinct_labelled_normalized"]==1944
        assert physical_census["maximum_theorem"]=="SparseHalfSuite.Census.census_maximum" and physical_census["threshold"]=="7/100"
        evidence.extend(["tools/census_physical.py","build/census-physical.json"])
        del gaps["spherical_census"]
    from window_controls_receipt import verify as check_window_controls
    window_controls=check_window_controls()
    assert window_controls==read(OUT/"build/window-controls-physical.json")
    assert len(window_controls["cases"])==window_controls["strict_count"]==42 and window_controls["small_budget_count"]==31
    assert window_controls["source_bank"]==70 and window_controls["method_counts"]=={"scale":16,"shore":25,"half-cross":1}
    assert not window_controls["external_mathematical_hypotheses"] and not window_controls["compiled_decisions_in_physical_theorems"]
    for name,pin in window_controls["modules"].items():
        assert new[name]["source"]==pin["source"] and new[name]["olean"]==pin["object"] and new[name]["receipt_sha256"]==pin["receipt"]
    assert window_controls["theorem"] in new["Main_WindowControlsComplete"]["declarations"]
    evidence.extend(["tools/window_controls_receipt.py","build/window-controls-physical.json"])
    del gaps["window_controls"]
    from repaired_mode_receipt import checked as verify_repaired_mode
    repaired_mode=verify_repaired_mode(new)
    assert repaired_mode==read(OUT/"build/repaired-mode-physical.json")
    evidence.extend(["tools/repaired_mode_receipt.py","tools/repaired_mode_data.py","tools/repaired_shore_check.py","build/repaired-mode-physical.json"])
    table_proof=None
    if (OUT/"build/control-table-complete.json").is_file():
        from control_table_complete import verified as verify_published_controls
        from control_extrema_fields import release as verify_control_costs
        from control_intervals_receipt import verify as verify_control_intervals
        table_proof=verify_published_controls()
        assert table_proof==read(OUT/"build/control-table-complete.json")
        ordinary_table=verify_control_costs(new)
        interval_table=verify_control_intervals()
        assert interval_table==read(OUT/"build/control-intervals-physical.json")
        for mod,pin in interval_table["modules"].items():
            assert pin==read(base/"receipts"/(mod+".json")),mod
            assert (new[mod]["source"],new[mod]["olean"],new[mod]["receipt_sha256"])==(pin["source"],pin["olean"],sha(base/"receipts"/(mod+".json"))),mod
        assert ordinary_table==read(OUT/"build/control-extrema-ordinary.json")
        assert (table_proof["exact_minima"],table_proof["enclosures"],len(table_proof["rows"]))==(62,8,70)
        for mod,pin in table_proof["proofs"].items():
            assert pin["declaration"] in new[mod]["declarations"]
            assert (new[mod]["source"],new[mod]["olean"],new[mod]["receipt_sha256"])==(pin["source"],pin["object"],pin["receipt"])
        evidence.extend(["tools/control_table_complete.py","tools/control_extrema_fields.py","tools/control_extrema_models.py",
            "tools/control_intervals_receipt.py","tools/control_intervals_witnesses.py","tools/control_halves_annex.py",
            "build/control-table-complete.json","build/control-extrema-ordinary.json","build/control-extrema-models.json",
            "build/control-intervals-physical.json","build/control-intervals-rational.json","build/control-extrema-fields.json",
            "main_paper/en/anc/physical-halves.json","main_paper/es/anc/physical-halves.json"])
        del gaps["control_minima"]
    six_site_closure = None
    physical_receipt = OUT/"build/colored-physical-closure.json"
    if "Main_ColoredPhysicalClosure" in new or physical_receipt.is_file():
        assert "Main_ColoredPhysicalClosure" in new and physical_receipt.is_file()
        from colored_release_gate import audit as check_physical_duals
        six_site_closure = check_physical_duals(new, receipts, physical, per_type)
        evidence.extend(["tools/colored_physical_closure.py", "tools/colored_release_gate.py",
                         "tools/colored_prior_wedge.py", "tools/colored_leaf_allocation.py",
                         "build/colored-physical-closure.json", "build/colored-box-receipts.json",
                         "build/colored-orbit-ordinary.json", "build/colored-orbit-marked.json",
                         "build/colored-orbit-gram.json", "build/colored-joint-register.json"])
        from colored_prior_replay import register as replayed_predecessors
        prior_cases=replayed_predecessors()
        assert prior_cases==read(OUT/"build/colored-prior-inputs/index.json")
        assert list(prior_cases)==["b03","b05","b07","b08","b09"]
        assert "every minimum cut" in prior_cases["b07"]["scope"] and "23/50" in prior_cases["b07"]["scope"]
        assert prior_cases["b07"]["threshold"]=="488999/20000000"
        evidence.extend(["tools/colored_prior_replay.py","build/colored-prior-inputs/index.json"])
        evidence.extend("build/colored-prior-inputs/"+key+".json" for key in prior_cases)
        del gaps["six_site_rows"]
    if documentary_catalogue["complete_documentary_audit"]:
        assert (documentary_catalogue["source_rows"], documentary_catalogue["distinct_cards"],
                documentary_catalogue["cycles"], documentary_catalogue["undisposed_rows"]) == (3319, 2046, 83, 0)
        del gaps["catalogue"]
    if "Main_DensityWindowComplete" in new:
        endpoint = new["Main_DensityWindowComplete"]
        assert endpoint["declarations"] == sorted(density["formal_endpoints"]) == sorted(purchases["endpoints"])
        assert (len(purchases["grids"]),purchases["coefficients_checked"],len(purchases["types"])) == (8,258,78)
        assert purchases["compiled_evaluation"] is False
        for name,expected in purchases["modules"].items():
            actual=new[name]
            assert (actual["source"],actual["olean"],actual["receipt_sha256"],actual["declarations"]) == (
                expected["source"],expected["olean"],expected["receipt"],sorted(expected["declarations"]))
        del gaps["density_purchases"]
    if "Main_ForestArchiveEntire" in new:
        assert accounted==99075 and joint["total_distinct"]==99075
        assert new["Main_ForestArchiveEntire"]["declarations"]==sorted(
            "SparseHalfSuite.Cuts.Archive.Historical.Entire."+q for q in ("full","universal","nominal"))
        assert upper_receipt["denominator"]==98886 and topology["root_leaves"]==[189,98886]
        replay=read(OUT/"build/forest-universal-instance.json")
        assert replay["covered_upper"]==98886 and replay["covered_lower"]==189
        assert replay["archive"]==topology["archive_sha256"] and replay["threshold"]=="49/2000-2^-7000000"
        assert replay["object"]==new["Main_ForestArchiveEntire"]["olean"]
        assert replay["receipt"]==new["Main_ForestArchiveEntire"]["receipt_sha256"]
        assert replay["clean_receipt"]==sha(OUT/"build/forest-archive-replay/Main_ForestArchiveEntire.reproduced.json")
        del gaps["nominal_forest"],gaps["shifted_forest"]
    from historical_atom_receipt import build as checked_historical_endpoints
    historical_endpoints = checked_historical_endpoints()
    assert historical_endpoints == read(OUT/"build/historical-atom-and-cheap-cut.json")
    assert set(historical_endpoints["records"])=={"MONEST-IS07","MONCOT-CUT380"}
    assert len(historical_endpoints["types"])==33 and len(historical_endpoints["independent_dependency_replays"])==12
    for name,pin in historical_endpoints["modules"].items():
        assert new[name]["source"]==pin["source"] and new[name]["olean"]==pin["olean"]
        assert new[name]["declarations"]==sorted(pin["declarations"]) and new[name]["receipt_sha256"]==pin["receipt"]
    evidence.extend(["tools/historical_atom_receipt.py","build/historical-atom-and-cheap-cut.json"])
    for name in sorted(historical_endpoints["independent_dependency_replays"]):
        evidence.extend(f"build/historical-atom-replay/{name}{ext}" for ext in (".independent.json",".log.json"))
    from printed_theorem_types import audit as inspect_public_types, AUX as unnumbered_results
    type_file=OUT/"build/printed-theorem-types.json"
    if type_file.is_file():
        types={d:inspect_public_types(d) for d in DOCS}
        assert types==read(type_file)
        from priority_type_review import check as cross_read_priority
        priority_read=cross_read_priority()
        assert priority_read==read(OUT/"build/priority-type-review.json")
        evidence.extend(["tools/priority_type_review.py","build/priority-type-review.json"])
        from companion_type_review import checked as cross_read_companions
        companion_read=cross_read_companions()
        assert companion_read==read(OUT/"build/companion-type-review.json")
        evidence.extend(["tools/companion_type_review.py","build/companion-type-review.json"])
        assert sum(len(v["statements"]) for v in types.values())==39+len(unnumbered_results)
        for doc,book in types.items():
            for label,statement in book["statements"].items():
                assert statement["en"].get("number")==statement["es"].get("number"),label
                assert all(q in book["declarations"] for q in statement["declarations"])
        evidence.extend(["tools/printed_theorem_types.py","build/printed-theorem-types.json"])
        for d in DOCS:
            for job in types[d]["raw_jobs"]:
                evidence.extend("build/printed-theorem-types/"+job+suffix for suffix in (".lean",".log.json",".inputs.json"))
    else:
        gaps["printed_kernel_types"]={"pending":"Final type and axiom comparison for all 39 numbered statements in both languages."}
    from site_law_receipt import verify as checked_site_laws
    site_instances=checked_site_laws()
    assert site_instances==read(OUT/"build/site-law-instances.json")
    assert [r["sites"] for r in site_instances["instances"]]==gaps["site_laws"]["expected_site_counts"]
    assert [r["rows"] for r in site_instances["instances"]]==gaps["site_laws"]["archival_rows"]
    assert [r["cuts"] for r in site_instances["instances"]]==[128,64,512]
    assert all(r["deficit"]==gaps["site_laws"]["deficit"] for r in site_instances["instances"])
    for name,pin in site_instances["modules"].items():
        assert new[name]["source"]==pin["source"] and new[name]["olean"]==pin["object"]
        assert new[name]["receipt_sha256"]==pin["receipt"] and set(new[name]["declarations"])==pin["declarations"].keys()
    assert site_instances["theorem"] in new["Main_WitnessSiteComplete"]["declarations"]
    del gaps["site_laws"]
    evidence.extend(["tools/site_law_instances.py","tools/site_law_receipt.py","build/site-law-instances.json"])
    evidence.extend(["tools/spherical_exact_examples.py","build/spherical-exact-examples.json"])
    from clean_public_theorems import checked as verify_rebuilt_conclusions
    rebuilt=verify_rebuilt_conclusions()
    assert rebuilt==read(OUT/"build/public-theorem-replay/index.json")
    assert set(r["paper"] for r in rebuilt.values())=={"main","cayley","rigidity","inertia"}
    for name,r in rebuilt.items():
        assert (r["source"],r["object"],sorted(r["declarations"]))==(new[name]["source"],new[name]["olean"],new[name]["declarations"])
    evidence.extend(["tools/clean_public_theorems.py","tools/lean_legacy_replay.py","build/public-theorem-replay/index.json"])
    return {"physical_control_table":table_proof,"fixed_window_controls":{"theorem":window_controls["theorem"],"certificates":len(window_controls["cases"]),"strict":42,"small_budgets":31},"centered_census":centered_census,"spherical_census":physical_census,"exact_spherical_examples":spherical_examples,"clean_public_conclusions":rebuilt,"coverage_obligations":gaps,"joint_forest_inputs":original_duals,"joint_forest_replays":joint,"joint_fraction_scan":{k:scan[k] for k in ("inspected","passed","inconclusive","intervals","modes")},"archival_roots":{"shape":topology,"lower":lower}, "six_site_physical_closure":six_site_closure,"physical_row_register":physical,"six_site_linear_rows":{"physical_scalar_families":scalar["row_names"],"physical_scalar_multipliers":scalar["active"],"names":len(recipes["used_row_names"]),"positive_multipliers":recipes["nonzero_multipliers"]},"six_site_base_orbits":base_orbits,"six_site_geometric_products":geometric_products,"six_site_feature_orbits":feature_orbits,"six_site_auxiliary_projections":projected,"six_site_flag_squares":square_orbits,"nominal_forest_leaf_checks":certificate_groups, "colored_refinement_checks":{"certificates":len(per_type),"marked_comparisons":sum(v["refinements"] for v in per_type.values()),
            "file_sha256":{name:sha(OUT/name) for name in ("tools/colored_dual_vectors.py","tools/colored_type_tables.py","build/colored-per-type.json","build/colored-kernel-tables.json")}}, "colored_leaf_geometry": {"receipt_sha256":sha(OUT/"build/colored-box-receipts.json"),"leaves":receipts["closed_leaves"],"dual_bounds":receipts["strict_ceilings"]}, "analytic_declarations":analytic, "regional_cut_coverage":{name: {"module": mod, "declaration":dec} for name,(mod,dec) in guards.items()},
            "three_frontier_laws":{"theorem":site_instances["theorem"],"instances":site_instances["instances"],
                "compiled_sites":site_instances["compiled_sites"],"compiled_consequences":site_instances["compiled_consequences"]},
            "heavy_fibre_and_three_eightieths":{"records":historical_endpoints["records"],
                "source_type_register":historical_endpoints["type_register_sha256"],
                "independently_reproduced_dependencies":len(historical_endpoints["independent_dependency_replays"])},
            "density_windows":{"endpoints":purchases["endpoint_types"],"module":"Main_DensityWindowComplete",
                "grids":len(purchases["grids"]),"bernstein_coefficients":purchases["coefficients_checked"],
                "type_register_sha256":purchases["type_register_sha256"],"external_inputs":purchases["external_inputs"]},
            "ordinary_minimum_degree_criterion":degree_in_lean,
            "perturbed_one_mode_bounds":{"receipt":"build/repaired-mode-physical.json","conclusions":repaired_mode["conclusions"],"modal_budget":repaired_mode["modal_budget"],"physical_half":repaired_mode["physical_half"]},
            "historical_catalogue_dispositions":documentary_catalogue,
            "rigidity_equality_and_window": {label: {"module": mod, "declaration": name} for label, (mod, name) in rigidity.items()},
            "lean_version":"4.21.0","complete_mathematical_coverage":not bool(gaps),
            "scope_evidence_sha256":{name:sha(OUT/name) for name in evidence},
            "archived":archived,"new":new,
            "release_sha256":{p.relative_to(OUT).as_posix():sha(p) for p in targets}}

if __name__ == "__main__":
    dump(OUT / "lean_suite_manifest.json",check_formal())
