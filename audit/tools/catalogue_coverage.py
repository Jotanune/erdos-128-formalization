"""Keep a row for every historical catalogue entry, including undetermined correspondences."""
from pathlib import Path
import hashlib
from collections import Counter
import re
from census import OUT, CP, MON, read, sha, dump

RIGIDITY = {
    "IN01": ("rigidity","r:window","Rigidity_WindowCompletion","transferencia al límite en el intervalo de independencia utilizado, con completación finita demostrada"),
    "IN04": ("rigidity","r:pairs","Rigidity_KernelQuantile","precio de cuantil y tratamiento de su átomo, en la prueba de igualdad"),
    "IN07": ("rigidity","r:window","Rigidity_WindowCompletion","el paso de proximidad en norma de corte a edición se explica en la prueba; el teorema finito de Petersen se cita como entrada"),
    "TE01": ("rigidity","r:defects","Rigidity_OccurrenceClass","la clasificación finita y los reguladores de sus modelos son entradas externas; el paso a una sucesión saturada de seis o doce ocurrencias es formal"),
    "TE02": ("rigidity","r:defects","Rigidity_ChvatalOccurrence","nueve tablas de colores comprobadas en Lean y clase completa de ocurrencias de Chvátal a 23/1152, incluidos los 256 soportes y siete órbitas; el segundo grafo de Meringer alcanza 23/1152 en Rigidity_SecondExclusive; la clasificación finita completa está enlazada en Rigidity_OccurrenceBound"),
    "TE03": ("rigidity","r:defects","Rigidity_ThirdIndependence","poda cuantitativa bajo las dos restricciones simultáneas, en §5"),
    "TE04": ("rigidity","r:defects","Rigidity_FiniteCoverBound","cubiertas finitas de toda multiplicidad y sus ventanas, incluidos los bloques difusos"),
    "TE05": ("rigidity","r:defects","Rigidity_VegaPublished","published_vega da la cota estricta 59/3000 desde la regularización publicada y el teorema ordinario del núcleo"),
    "TE06": ("rigidity","r:defects","Rigidity_ThirdConstants","ventana estricta de umbral 1151/57600 cerca de grado e independencia un tercio"),
    "TE07": ("rigidity","r:defects","Rigidity_ThirdSampling","reparación de grados por clonación en una aproximación finita en norma de corte; muestreo ordinario tipado"),
    "IN02": ("rigidity","r:pairs","Rigidity_KernelPairBounds","descomposición y compra de parejas"),
    "IN03": ("rigidity","r:pairs","Rigidity_KernelPairBounds","desigualdad entre masas"),
    "IN05": ("rigidity","r:scalar","Rigidity_Scalar","igualdad en la desigualdad escalar"),
    "IN06": ("rigidity","r:equality","Rigidity_GraphonRepresentatives","clasificación casi por doquier"),
    "IN08": ("rigidity","r:window","Main_RegionalUnconditional","ventana cualitativa de independencia con la completación discreta demostrada"),
    "TE08": ("rigidity","r:defects","Rigidity_ThirdSampling","regular_third_graphon da 23/1152 para todo grafón admisible regular de grado e independencia un tercio"),
    "TE09": ("rigidity","r:defects","Rigidity_ThirdConstants","ventana sin restricciones para cada umbral mayor que 23/1152; el radio para 1151/57600 es existencial"),
    "O49": ("rigidity","r:defects","Rigidity_Quotient","cociente finito uniforme"),
    "O50": ("rigidity","r:kernel","Rigidity_KernelQuotientBounds","teorema finito de Razborov como entrada"),
    "O51": ("rigidity","r:kernel","Rigidity_KernelDefectWindow","parámetros de Clebsch"),
    "X26": ("rigidity","r:kernel","Rigidity_KernelDefectWindow","cociente medible y ventana sobre compactos"),
}

# Keys with no historical identifier are looked up only in the monograph.
# Each note records the location of the mathematical statement and the scope of any formal evidence.
MONOGRAPH = {
    "SELECT-BM": ("t:policy","Main_SignatureClones","Selectores constantes por firma, monotonía, mínimo sin referencias, invariancia bajo clonación y saturación de las clases gemelas en §6. La matriz orientada figura en Main_SignatureCells."),
    "SELECT-B4": ("t:policy","Main_SignatureRealWeights","En §6 se documentan las cuatro cotas restringidas de Higman–Sims, la comparación con 7/400 y el alcance racional del algoritmo. El censo de órbitas se ha reproducido en aritmética exacta fuera de Lean. La cifra de independencia de la ficha no se emplea para la barrera."),
    "L01": ("l:continuity","HalfEnergy","símplex cerrado, existencia del mínimo y caras de peso cero"),
    "L02": ("l:continuity","HalfExtremes","intercambio de dos sitios y minimizador extremo en §2"),
    "L03": ("t:forest","Rigidity_WeightedMantel","resto cuadrático de la completación en §3"),
    "L04": ("t:forest","Main_ForestCoordinates","envolvente en las dos ramas, también tras restaurar las aristas de la orilla"),
    "EXT-BCL": ("t:cutwindow",None,"teorema publicado sobre grafos ordinarios, invocado en §2"),
    "L05": ("t:cutwindow","Main_DensityBoundary","transferencia del corte sobre el símplex cerrado en §2"),
    "L08": ("t:forest","Main_SmallCutMoment","compras puras y doble conteo en la orilla mayor, §3"),
    "L09": ("t:forest","Main_SmallCutPhysical","un corte de coste hasta 1/25 implica la cota 3/125"),
    "L10": ("t:forest","Main_ForestRoots","parámetros x,z,i,l y las dos cajas iniciales de §3"),
    "CUT-LIPSCHITZ": ("t:forest","Main_SmallCutPhysical","cota 3/125+(43/100)(i-1/25)_+ para i≤401/10000 en §3"),
    "L06": ("t:forest","Main_ForestTilt","guarda de densidad al mezclar con la medida uniforme de una arista; conexión expuesta en la prueba de las guardas"),
    "L07": ("t:forest","Main_ForestPriceCap","grado y precio en el soporte de un mismo corte mínimo; se identifican las guardas locales"),
    "L11": ("t:forest","Main_ForestReducedCut","campo reducido y reserva común para todas las compras, §3"),
    "L12": ("t:forest","Main_PriceMoment","precio inferior de compra puntual en una vecindad; cota superior por disjunción en Main_SiteMoments"),
    "L13": ("t:forest","Main_PhysicalDual","los tres momentos y las dos medias en la evaluación física de una fila dual"),
    "L14": ("t:forest","Main_PhysicalDual","dos techos sobre la misma ley; Main_ForestArchiveEntire especializa los lectores aceptados a las dos raíces"),
    "L15": ("t:forest","Main_ForestSquaredMoments","ambas desigualdades cuadráticas tras tomar esperanzas; parte del control del sesgo"),
    "L16": ("t:forest","Main_MarkedBill","cuenta de las tres partes del coste de un corte físico con dos marcas"),
    "L17": ("t:forest","Main_ForestUniformPurity","pureza de las dos referencias uniformes con la misma raíz y el bloque bipartito"),
    "L24": ("t:forest","Main_ForestPolynomialReader","polinomios afines de precio y verificación de Bernstein; para la cota universal, Main_ForestArchiveEntire reúne las exclusiones físicas hoja a hoja"),
    "L25": ("t:forest","Main_ForestArithmeticJetBernstein","validez del intérprete centrado y de los coeficientes de Bernstein; el bosque completo utiliza también exclusiones alternativas para sus cajas"),
    "L18": ("t:forest","Main_DegreePurity","cota ponderada por grado para una bipartición concreta, incluidas guardas de signo"),
    "L19": ("t:forest","Main_InsideResidual","cobro interior con el mínimo de la energía residual; su identificación física en Main_ForestResidual"),
    "L20": ("t:forest","Main_ReferenceSkew","retirada proporcional y control del sesgo medio con la misma raíz"),
    "L22": ("t:forest","Main_ForestNeighbourGuard","la compra de vecindad y el control de varianza son guardas necesarias de la ley de orilla; las rutas aceptadas se componen en Main_ForestArchiveEntire"),
    "L23": ("t:forest","Main_MarkedLottery","desigualdades necesarias de la lotería de dos referencias, utilizadas junto con los demás lectores en la instancia integral del bosque"),
    "L21": ("t:forest","Main_Cuts","ecuación de la lotería de un corte en §3"),
    "L26": ("t:forest","Main_Forest","cobertura combinatoria y libro de alturas; la instancia del bosque enlaza las 99.075 hojas a sus exclusiones físicas y al umbral desplazado"),
    "PUB-KRIV": ("t:forest",None,"introducción anterior al enunciado; cota publicada 1/36"),
    "PUB-RAZ": ("t:forest",None,"introducción anterior al enunciado; cota publicada 27/1024"),
    "PUB-SARID": ("t:forest",None,"antecedente 131/5000 atribuido al manuscrito público"),
    "PUB-CUT2587": ("t:forest",None,"antecedente 2587/100000 atribuido al manuscrito público"),
    "CERT02450": ("t:forest","Main_Forest","recibo racional de cobertura y prueba Lean completa de la cota universal desde las hipótesis publicadas de corte"),
    "VALID02450": ("t:forest",None,"distinción entre replay integral y reconstrucción independiente con muestreo estratificado"),
}
HISTORICAL = {**RIGIDITY,
    "K06": ("inertia","i:width","Inertia_HeavyCover","Transferencia entre un independiente pesado y una cubierta ligera de una parte anticompleta, con su cota de masa y su condición sobre los aislados, antes de la proposición de anchura."),
    "K02": ("inertia","i:balance","Inertia_UpperLaw","Cada sitio está lleno en una mitad extrema óptima del mismo máximo interior positivo. Dos mitades que cubren todos los sitios son binarias y complementarias por Inertia_UpperPrice.covering_pair_complements."),
    "K03": ("inertia","i:balance","Inertia_UpperLaw","En un máximo local positivo la selección del precio superior produce una ley sobre a lo sumo |V| medios extremos con holgura esperada estrictamente positiva en cada sitio."),
    "K04": ("inertia","i:balance","Inertia_InteractionTriangle","Para una misma mezcla equilibrada sin precio legal de holgura nula: todas las vecindades de interacción tienen masa inclinada al menos 1/2 y los independientes menos de 1/2. Resulta un triángulo entre tres mitades físicas distintas."),
    "K05": ("inertia","i:balance","Inertia_SupportPrice","En cualquier mitad extrema globalmente óptima de energía positiva, si w_j>σ>0, todo umbral admisible domina estrictamente σ veces el grado inducido de cada sitio ocupado."),
    "K01": ("inertia","i:balance","Inertia_BalancedOptima","En un máximo local interior, una ley sobre a lo sumo |V| mitades extremas y precios admisibles tiene holgura esperada constante y campo medio al menos 4β en todo sitio. La selección por proyección y la reducción del soporte están comprobadas en Lean."),
    "CD01": ("main","t:cutwindow","Main_DensityBoundary","apartados de densidad del teorema publicado y conversión a pesos reales"),
    "CD02": ("main","t:forest","Main_ForestCoordinates","borrado de las aristas interiores de la orilla y restitución en la misma mitad"),
}

MODEL_SOURCE = "02_DEFINICIONES_Y_MODELO/MODELO_Y_REPRESENTANTES.md"
STRUCTURE_SOURCE = "04_RESULTADOS_ESTRUCTURALES/ESTRUCTURA_GLOBAL_Y_OWN.md"
EXPLICIT_MONOGRAPH = {
    "MON-MOD-01": ("main","l:continuity","HalfExtremes","existencia, intercambio y redondeo en la sección sobre el símplex; la evidencia enlazada es la del óptimo extremo", MODEL_SOURCE),
    "MON-MOD-02": ("inertia","i:width","Inertia_Minimum","reducción por identificación de sitios y camino de tres aristas en soporte mínimo en la sección de separadores", MODEL_SOURCE),
    "MON-MOD-03": ("main","l:continuity","Main_CutBoundary","todos los volteos de un corte mínimo y su ganancia; redondeo sin cuota y balance de la mitad complementaria en Main_FractionalCut", MODEL_SOURCE),
    "MON-MOD-04": ("main","l:continuity","Main_OptimalFace","condición de campo, no adyacencia de parciales y descomposición convexa de todo óptimo; el contraejemplo histórico a suficiencia no se usa", MODEL_SOURCE),
    "MON-MOD-05": ("inertia","i:width","Inertia_MinimumTransport","Hall estricto en los independientes, Hall débil en todo conjunto y transporte simétrico de masas reales, en el pasaje que precede a la proposición", MODEL_SOURCE),
    "MONEST-EXTREMO": ("main","l:continuity","Main_QuotaExtreme","óptimo extremo en toda caja con cuota factible y continuidad de la mitad en la sección del símplex", STRUCTURE_SOURCE),
    "MONEST-COCIENTE": ("main","l:continuity","Main_DiscreteCompletion","transferencia entre pesos racionales y uniformes por fibras independientes y paso a pesos reales en la sección del símplex", STRUCTURE_SOURCE),
}

def reconciliation():
    source = OUT/"build/source-census.json"
    data = read(source)
    provenance = read(OUT/"build/provenance.json")
    claims = {r["id"]:r for r in provenance["claims"]}
    ids = {e["id"] for e in data["catalog_checkpoint1"]}
    assert set(HISTORICAL)<=ids
    assert {"MONCOT-"+k for k in MONOGRAPH} <= {r["id"] for r in data["monograph_records"]}
    from catalogue_extension_sources import extension_sources
    from catalogue_forest_aliases import forest_aliases
    aliases = forest_aliases()
    from catalogue_scoped_queue import queued_records
    queue = queued_records()
    from catalogue_review_records import review_records
    historic_reviews = review_records()
    from catalogue_method_witnesses import method_witnesses
    witnessed = method_witnesses()
    assert historic_reviews.keys().isdisjoint(witnessed)
    historic_reviews.update(witnessed)
    from catalogue_printed_sources import printed_sources
    shelf=OUT.parent/"Checkpoint1/01_INVENTARIO"
    external = extension_sources(shelf)
    article_sources=printed_sources(shelf)
    assert external.keys().isdisjoint(article_sources)
    external.update(article_sources)
    from catalogue_selected_support import selected_support
    scoped_support = selected_support()
    assert external.keys().isdisjoint(scoped_support)
    external.update(scoped_support)
    from catalogue_balance_sources import pinned_sources
    pinned_balance = pinned_sources()
    from catalogue_public_locations import locations
    structural = locations()
    from catalogue_primary_index import source_registry
    primary, copied, source_statuses, source_files = source_registry()
    from catalogue_claim_register import verify_register
    portable = verify_register()
    entries = []
    def add(origin, key, legacy, label, status, sources):
        addressed = HISTORICAL.get(legacy)
        if origin=="monografía" and key.startswith("MONCOT-") and key[7:] in MONOGRAPH:
            addressed = ("main",*MONOGRAPH[key[7:]])
        row = dict(catalogue=origin, id=key, historical_id=legacy, title=label,
                   recorded_status=status, listed_sources=sources,
                   disposition="pendiente de cotejo individual")
        row["catalogue_primary_card"] = primary[(origin, key)]
        row["portable_card"] = ("checkpoint/" + (key if origin == "Checkpoint1" else copied[key])
                                if origin == "Checkpoint1" or key in copied else "monograph/" + key)
        if origin=="monografía" and key in source_statuses:
            row.update(source_statuses[key])
        if origin=="monografía" and key in historic_reviews and not addressed and key not in aliases and key not in EXPLICIT_MONOGRAPH:
            row.update(historic_reviews[key])
        if origin=="monografía" and key in queue:
            assert not addressed
            row.update(queue[key])
        if origin=="monografía" and key in aliases:
            equivalence = aliases[key]
            addressed = ("main",*MONOGRAPH[equivalence["equivalent_public_record"][7:]])
            row.update(equivalence)
        if origin=="Checkpoint1" and key in external:
            assert external[key]["primary_member"] in sources
            row.update(external[key])
        if origin=="monografía" and key in EXPLICIT_MONOGRAPH:
            *addressed, filename = EXPLICIT_MONOGRAPH[key]
            row.update(primary_document=filename,primary_sha256=sha(MON/filename))
        if origin=="monografía" and key in structural:
            assert not addressed
            addressed, receipts=structural[key]
            row.update(receipts)
        if legacy in pinned_balance:
            row["primary_proof_sources"] = pinned_balance[legacy]
        if addressed:
            doc,tag,module,scope = addressed
            assert claims[tag]["doc"]==doc
            row.update(disposition="ubicación identificada",article=doc,tex_anchor=tag,
                       anchor_number=claims[tag]["number"],location_note=scope)
            if module:
                obj=OUT/"lean_suite"/(module+".lean")
                row.update(lean_evidence=module,lean_source_sha256=sha(obj))
        if re.search(r"abierto|conjetura|pendiente|sin.verificar|NEEDS_INDEPENDENT_REVIEW|^OPEN$",str(status),re.I):
            row["source_limits_acceptance"]=True
        entries.append(row)
    for row in data["catalog_checkpoint1"]:
        add("Checkpoint1",row["id"],row["id"],row["result"],row["status"],row["sources"])
    for row in data["monograph_records"]:
        add("monografía",row["id"],row["id_historico"],row["nombre"],row["estado"],[])
    # Confirm copied entries by identifier, full title and recorded status. The
    # historical source is still one claim; matching it does not prove it in Lean.
    first = {row["id"]: row for row in entries if row["catalogue"]=="Checkpoint1"}
    duplicates = 0
    for row in entries:
        base = first.get(row["historical_id"])
        if row["catalogue"]=="monografía" and base and row["id"]=="HIST-"+base["id"] and (row["title"],row["recorded_status"])==(base["title"],base["recorded_status"]):
            assert copied[row["id"]] == base["id"]
            common = base["catalogue_primary_card"]["claim_fields_sha256"]
            assert row["catalogue_primary_card"]["claim_fields_sha256"] == common
            row["identical_catalogue_entry"] = {"catalogue":base["catalogue"],"id":base["id"],"claim_fields_sha256":common}
            if row["id"] in source_statuses and base["disposition"] == "pendiente de cotejo individual":
                base.update(source_statuses[row["id"]])
            if base["id"] in external:
                row.update(external[base["id"]])
            duplicates += 1
    from catalogue_arc_protocols import arc_results
    from catalogue_followup_sources import followup_results
    from catalogue_weaker_bounds import weaker_bounds
    from catalogue_archived_regions import archived_regions
    from catalogue_structural_origins import structural_origins
    from catalogue_checkpoint_summaries import checkpoint_summaries
    from catalogue_density_certificate import build as density_certificate
    transport = arc_results()
    followups = followup_results()
    assert transport.keys().isdisjoint(followups)
    transport.update(followups)
    for cases in (weaker_bounds(), archived_regions(), structural_origins(), checkpoint_summaries()):
        assert transport.keys().isdisjoint(cases)
        transport.update(cases)
    low_density=density_certificate()
    assert low_density==read(OUT/"build/catalogue-density-certificate.json")
    public_density={}
    for lang in ("en","es"):
        p=OUT/"main_paper"/lang/("main_"+lang+".tex")
        lines=p.read_text("utf-8").splitlines()
        for i,line in enumerate(lines):
            if line==r"\label{sec:density-purchases}":
                statement=lines[i+1]
                assert all(x in statement for x in ("23/1000","13/50","1/25","7/25"))
                public_density[lang]={"file":p.relative_to(OUT).as_posix(),"line":i+2,
                                      "statement_sha256":hashlib.sha256(statement.encode()).hexdigest()}
    if len(public_density)==2:
        transport["MONCOT-DENSIDAD023"]={"disposition":"ventana demostrada con signos racionales y alcance formal desglosado",
            "article":"main", "primary_bilingual_paragraph":public_density,"tex_anchor":"sec:density-purchases",
            "primary_document":low_density["raw_source"]["path"],"primary_sha256":low_density["raw_source"]["sha256"],
            "location_note":"Las ocho cajas y los argumentos de compra permiten 23/1000 para ρ≤13/50, o para ρ≤7/25 si i≤1/25 en el mismo original. La partición conjunta de doce piezas y el enlace con Lean se siguen por separado.",
            "independent_exact_receipt":"build/catalogue-density-certificate.json","new_proof_validation":True}
        legacy=read(OUT/"build/catalogue-claim-cards.json")["cards"]["monograph/HIST-T23-D"]
        statement=legacy["statement_fields"]["enunciado"]
        assert statement=="ρ≤13/50 o bien i≤1/25 y ρ≤7/25 implican β<23/1000."
        assert any(f.get("sha256")==low_density["raw_source"]["sha256"] for f in legacy["listed_sources"])
        transport["HIST-T23-D"]={**transport["MONCOT-DENSIDAD023"],"verified_alias_statement":statement}
    for row in entries:
        if row["catalogue"]!="monografía" or row["id"] not in transport:
            continue
        evidence = transport[row["id"]]
        if row["disposition"]=="pendiente de cotejo individual":
            row.update(evidence)
        else:
            row["individual_primary_passage"] = evidence
    from catalogue_monograph_concordance import monograph_cases
    monograph=monograph_cases()
    assert monograph==read(OUT/"build/catalogue-monograph-concordance.json")
    for row in entries:
        if row["portable_card"]!="monograph/"+row["id"] or row["id"] not in monograph:continue
        material=monograph[row["id"]]
        if row["disposition"]=="pendiente de cotejo individual":
            row.update(material)
            tag=material.get("tex_anchor")
            if tag in claims:row["anchor_number"]=claims[tag]["number"]
        else:
            row["concordancia_monografica"]=material
    from catalogue_typeset_results import typeset_results
    typeset = typeset_results()
    typeset_path = OUT/"build/catalogue-historical-theorem-passages.json"
    assert read(typeset_path)==typeset
    from catalogue_public_corollaries import public_corollaries
    public_typeset=public_corollaries(typeset)
    for row in entries:
        name = row["portable_card"].removeprefix("checkpoint/")
        if not row["portable_card"].startswith("checkpoint/") or name not in typeset:
            continue
        r = typeset[name]
        if name in public_typeset:
            row.update(public_typeset[name])
        row["typed_historical_result"] = {
            "file":typeset_path.relative_to(OUT).as_posix(), "key":name,
            "body_digests":[x["statement_sha256"] for x in r["typeset_archive"]]}
        if row["disposition"]=="pendiente de cotejo individual" and "editorial_private_scope" in r:
            row.update(disposition="resultado auxiliar localizado en la monografía histórica y reservado en el archivo",
                       public_theorem_mapping=False, new_proof_validation=False,
                       location_note=r["editorial_private_scope"], historical_hypotheses=r["individual_hypotheses"],
                       historical_conclusion=r["individual_conclusion"], historical_limits=r["individual_limits"])
    from catalogue_scoped_tables import scoped_tables
    historical_cases = scoped_tables()
    from catalogue_exchange_fibres import exchange_fibres
    fibres=exchange_fibres()
    assert fibres.keys().isdisjoint(historical_cases)
    historical_cases.update(fibres)
    from catalogue_profile_certificates import profile_records
    from catalogue_double_covers import double_covers
    from catalogue_weighted_foundations import weighted_foundations
    from catalogue_root_profiles import root_profiles
    from catalogue_degree_scopes import degree_scopes
    from catalogue_graphon_literature import graphon_claims
    from catalogue_grotzsch_cases import grotzsch_cases
    from catalogue_exchange_proofs import exchange_proofs
    from catalogue_checkpoint_remainder import cases as checkpoint_remainder
    checkpoint_cases=checkpoint_remainder()
    from catalogue_scoped_mechanisms import mechanisms
    extra=mechanisms()
    assert extra==read(OUT/'build/catalogue-scoped-mechanisms.json')
    from catalogue_parent_proofs import parent_proofs
    parent_rows=parent_proofs()
    assert parent_rows==read(OUT/'build/catalogue-parent-proofs.json')
    for key,profile_source in (profile_records() | double_covers() | weighted_foundations() | root_profiles() | degree_scopes() | graphon_claims() | grotzsch_cases() | exchange_proofs() | parent_rows | extra | checkpoint_cases).items():
        if key in historical_cases:
            profile_source["additional_case_table"]=historical_cases[key]
        historical_cases[key]=profile_source
    for row in entries:
        case = historical_cases.get(row["historical_id"])
        if not case or row["portable_card"]!="checkpoint/"+row["historical_id"]:
            continue
        if row["disposition"]=="pendiente de cotejo individual":
            row.update(case)
            if row.get('tex_anchor') in claims:
                row['anchor_number']=claims[row['tex_anchor']]['number']
        else:
            row["scoped_case_table"] = case
    checkpoint=read(CP/"checkpoint4_manifest.json")
    cycles=checkpoint["nexus_cycles"]
    from catalogue_cycle_receipts import cycle_sources
    cycle_receipts=cycle_sources(cycles,checkpoint["files"])
    assert [r["cycle"] for r in cycles]==[f"B{i:02}" for i in range(1,84)]
    suites = {}
    for record in cycles:
        num = int(record["cycle"][1:])
        if num in (3,5,7,8,9,23,24,29,33,34,35):
            tag = "sec:trace-regions"
        elif num in (36,37,38,39,40,52,56):
            tag = "sec:residual-recuts"
        elif num in (1,2,6,12,13,14,18,70):
            tag = "t:forest"
        elif num==4:
            tag = "eq:coloredhalves"
        elif num in (16,17):
            tag = "t:forest"
        elif 71<=num<=83:
            tag = "sec:flags"
        else:
            tag = None
        suites[record["cycle"]] = {"title":record["title"],"source_scope":record["applicability"],
                                  "archived_result":cycle_receipts[record["cycle"]],
                                  "evidence":record["evidence"],"main_anchor":tag,
                                  "disposition":"ubicación identificada" if tag else "pendiente de cotejo individual"}
    from catalogue_cycle_scopes import archived_cycle_scopes
    supplement=archived_cycle_scopes(suites,checkpoint["files"])
    assert set(supplement)=={k for k,v in suites.items() if v["main_anchor"] is None}
    for key,scope in supplement.items():
        suites[key].update(scope)
    assert duplicates == len(copied) and len(primary) == len(entries)
    card_dispositions = {}
    for row in entries:
        if row.get("article"):
            tag = row.get("tex_anchor")
            row["anchor_number"] = claims[tag]["number"] if tag in claims else None
        previous = card_dispositions.setdefault(row["portable_card"],row["disposition"])
        assert previous == row["disposition"], (row["portable_card"], previous, row["disposition"])
    assert len(card_dispositions)==portable["distinct_source_cards"]
    return dict(census_sha256=sha(source), primary_files=source_files, portable_register=portable, cycles=suites,
                typeset_results=dict(file=typeset_path.relative_to(OUT).as_posix(),sha256=sha(typeset_path),indexed=len(typeset)),
                exact_catalogue_copies=duplicates, entries_after_identical_copies=len(entries)-duplicates, checkpoint_manifest_sha256=sha(CP/"checkpoint4_manifest.json"),
                counts=dict(Counter(r["disposition"] for r in entries)),
                distinct_card_counts=dict(Counter(card_dispositions.values())),
                interpretation="Los títulos repetidos no se deduplican por semejanza. Una fila sin cotejo puede coincidir con una parte ya publicada. La etiqueta del catálogo no valida por sí sola el enunciado ni la prueba.",
                entries=entries)

if __name__=="__main__":
    data=reconciliation()
    dump(OUT/"build/catalogue-reconciliation.json",data)
    print(data["counts"])
