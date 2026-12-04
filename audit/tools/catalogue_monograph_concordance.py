"""Concordance for independent monograph entries that do not duplicate the first catalogue."""
import json,re
from collections import Counter
from fractions import Fraction
from pathlib import Path
from census import OUT,sha
from catalogue_primary_index import canonical_hash
from catalogue_review_records import INDEX,reference
from assemble import DOCS

# Each group records an editorial decision about the named statements. Every row
# retains its complete domain, proof locator, dependency list, limitations and primary files.
GROUP={
"rutas numéricas antiguas y alcance de la cobertura actual":
 "HIST-CAND-2445 MONCOT-C02448 MONCOT-C02445-V1 MONCOT-C02445-V2 MONCOT-LEAN-C29 MONCOT-LEAN-C36 MONCOT-LEAN-C41 MONCOT-LEAN-C44",
"barrera del procedimiento o de la elección de campos":
 "HIST-NG-10 HIST-NG-06 REGMON-R3-RESERVE-NOGO REGMON-D4-CONSTANT REGMON-LOW-ENVELOPE",
"caso regional con las restricciones y el corte simultáneos de la fuente":
 "HIST-REG-01 CP3REF-REG-BAND CP3REF-REG-E116 CP3REF-REG-R4-ESC CP3REF-REG-R4-PAID CP3REF-REG-R4-PURE CP3REF-REG-R4-OTHER REGMON-AUX-R4-K0 REGMON-AUX-R4-MODE REGMON-AUX-R4-NEAR REGMON-AUX-R3-C11 REGMON-R2-SUPPORTS REGMON-R3-ETA REGMON-R4-ESC REGMON-R4-PURE REGMON-R4-BOTH-BIP REGMON-R4-SUPPORT REGMON-R3-RESERVE REGMON-R3-DOUBLE REGMON-R3-LOC REGMON-P7 REGMON-D7-INDEP REGMON-D7-FLOOR REGMON-D7-COR REGMON-BAND REGMON-BAND-FORK REGMON-E116 REGMON-LOW-SMALL",
"implicación histórica sujeta a una entrada o una activación adicional":
 "HIST-MENU-07 CP3REF-REG-LOWBASE REGMON-D7-FER-COND REGMON-LOW-GATE MONEST-AUD-REPARA02 MONEST-AUD-FLUJO12 MONEST-AC-X116-118",
"consecuencia física bajo la hipótesis histórica de corte, traza o codegrados":
 "HIST-T23-C HIST-T23-W MONCOT-I-STAR MONCOT-CUT300 MONCOT-CUT380 MONCOT-CROSS MONCOT-TRACE-STAB MONCOT-CODEG-FLOOR MONCOT-CODEG-STAB MONEST-ASTRA-CODEGRADO-PISO MONEST-ASTRA-CODEGRADO-CUBIERTA MONEST-ASTRA-CODEGRADO-TRUNCADO MONEST-CUOTA-CODEGRADO MONEST-PRIVADO-023 MONEST-PRIVADO-150 MONEST-AC-RIGIDEZ-CODEGRADOS MONEST-COLA-BAJA MONEST-COLA-ALTA",
"ocupaciones, compras y restituciones en la cara del símplex especificada":
 "MONCOT-MIXED-DELETE MONCOT-FLOW25 MONCOT-PRECIO4 MONCOT-REPAIR-C26 MONCOT-CUTBAL-DENSE MONCOT-TANGENT-C26 MONCOT-PRICE-X29 MONCOT-PRICE-X72 MONCOT-PRICE-ASTRA MONCOT-RESERVA-PRECIO MONEST-FG MONEST-TRIMMED MONEST-X80-X81 MONEST-IS01 MONEST-CUT-ALL MONEST-INDEPENDENCIA MONEST-IS07 REGMON-REC-R3-AFFINE REGMON-REC-R3-COV REGMON-REC-R3-OWN-C5",
"restricción sobre el contraejemplo seleccionado o su subgrafo inducido":
 "CP3REF-EST-05 CP3REF-EST-06 CP3REF-EST-06a CP3REF-EST-07 CP3REF-EST-09 CP3REF-EST-10 MONCOT-SMALL-PIECE MONEST-GF MONEST-SELECCIONES MONEST-MIN-ARISTAS MONEST-CUATRO-NEGATIVOS HISTPOST-IP75-D1",
"bloques de pentágonos, saturación e interfaces en los modelos prescritos":
 "HIST-F-UNIF CP3REF-F-UNIF CP3REF-F150 CP3REF-SAT150 CP3REF-ESTABILIDAD-C5-PETERSEN CP3REF-AGF150 MONEST-AGF-A1 MONEST-AGF-A2 MONEST-F-MODELO MONEST-F-PONDERADO",
"procedencia bibliográfica y alcance de la atribución":
 "CP3REF-EXT-RAZ-2022 CP3REF-EXT-KS-2006 MONCOT-PUB-EFRS",
"controles finitos y condiciones de completitud del catálogo":
 "MONCOT-FINITE21 MONCOT-FINITE22 MONEST-X82",
"identidad espectral, campo con restricciones o precio de un modo":
 "HIST-CP2/G01 MONCOT-G01 CP3-A MONEST-IP51-REPARACION HISTPOST-IP51-D1",
"reducción con su propio objeto, margen y clase de modelos":
 "MONEST-AC-ISLA-OCHENTA HISTPOST-IP03-D1 HISTPOST-IP04-D1 HISTPOST-IP58-D1 MONCOT-LOG-VECINDAD-BIPARTITA MONCOT-LOG-CUOTA-TRES-BLOQUES MONCOT-LOG-W240-FIBRAS",
"resultado publicado en la suite y expediente anterior":
 "HIST-LEAN-FINAL MONCOT-LOG-024861 MONEST-C5-ESTABILIDAD MONEST-HIGMAN-SIMS",
}
IDS={k:g for g,ks in GROUP.items() for k in ks.split()}
assert len(IDS)==sum(len(ks.split()) for ks in GROUP.values())==130
CASES={
"HIST-CAND-2445":"El nuevo registro presenta las dos raíces y la reducción 123→16 al umbral 489/20000. Las 3.208 hojas restantes permanecen fuera del certificado universal a 49/2000.",
"MONCOT-CUT380":"Se conserva la cota estricta 23/1000 a partir de cualquier corte de coste interno ≤ 3/80, sin hipótesis de densidad ni de minimalidad del corte.",
"MONEST-IS07":"Una clase independiente de gemelos de masa conjunta al menos la mitad de la independencia fuerza una mitad de coste a lo sumo 1/50. La prueba incluye el caso de un solo vértice, sin restricción de orden.",
"MONCOT-C02445-V2":"La primera fotografía termina en 123 regiones; la frontera editorial contiene 16 orígenes y 3.208 hojas. Se mantiene la fecha propia de cada certificado.",
"MONCOT-LEAN-C29":"El conteo de 66 módulos describe la entrega histórica. Los objetos y axiomas de la biblioteca de esta edición tienen su propio manifiesto.",
"MONCOT-FINITE21":"La prueba además requiere la completitud del catálogo histórico de grafos maximales. La refutación del test con seis marcas se conserva en las limitaciones de la ficha.",
"MONCOT-FINITE22":"Las restricciones necesarias de orden 22 y los testigos de las relajaciones se conservan sin atribuirles cobertura de todos los grafos de ese orden.",
"MONCOT-PUB-EFRS":"La recepción aquí documentada es la atribución por Krivelevich y Razborov. La fila identifica el pasaje de la publicación de 1994 que requiere examen para una atribución directa.",
"CP3REF-REG-LOWBASE":"La envolvente que descarta la restitución firmada deja una subregión sin pagar. Se localizan en el registro la hipótesis residual y el fallo del método.",
"REGMON-D7-FER-COND":"El argumento usa un presupuesto de error para la densidad monocromática anunciada. El régimen de densidad y el test de orden finito preceden a la implicación.",
"MONEST-AC-ISLA-OCHENTA":"La rama 1/80 del expediente se distingue de la mejora 1/85, que necesita una dependencia adicional. Se conserva el dictamen con sus condiciones inductivas.",
"MONEST-C5-ESTABILIDAD":"La sección sobre borrado del compañero de rigidez contiene ambos radios y la caracterización del caso de igualdad en el menor.",
"MONEST-HIGMAN-SIMS":"La comparación física 7/400 frente a 1319/61250 está en la sección sobre barreras. Los detalles de las once clases de cuatro referencias se localizan en los archivos de la ficha.",
"HIST-LEAN-FINAL":"La obligación antigua está resuelta por el objeto reproducido del teorema universal; el mínimo se alcanza en una mitad física por compacidad.",
"MONCOT-LOG-024861":"El teorema universal actual implica estrictamente 24861/1000000. La derivación del antiguo test finito a partir del registro de ejecución se conserva como procedencia independiente.",
}
def proof(module,decl):
    path=OUT/"lean_suite"/(module+".lean")
    rec=OUT/"lean_suite/receipts"/(module+".json")
    r=json.loads(rec.read_bytes())
    assert r["source"]==sha(path) and r["olean"]==sha(path.with_suffix(".olean"))
    assert any(q.endswith("."+decl) for q in re.findall(r"^#print axioms ([\w.]+)$",path.read_text("utf8"),re.M))
    assert "."+decl+"'" in r["output"]
    return dict(module=module,declaration=decl,source=r["source"],object=r["olean"],receipt=sha(rec))

def editions(doc,needles):
    out={}
    for lang in ("en","es"):
        path=OUT/DOCS[doc]/lang/(doc+"_"+lang+".tex")
        lines=path.read_text("utf8").splitlines()
        hits=[next(i for i,s in enumerate(lines,1) if f in s) for f in needles]
        out[lang]=dict(file=path.relative_to(OUT).as_posix(),lines=hits,passage_sha256=[canonical_hash(lines[i-1]) for i in hits])
    return out

def monograph_cases():
    records=json.loads(INDEX.read_bytes().decode("utf-8-sig"))["records"]
    cards=json.loads((OUT/"build/catalogue-claim-cards.json").read_bytes())["cards"]
    primary=sha(INDEX)
    assert primary=="462f6e81b833f85d402e779b7c38c70201f21b5fa027eb4469ca829574b0ee8c"
    out={}
    for n,r in enumerate(records,1):
        key=r["id"]
        if key not in IDS:continue
        d=cards["monograph/"+key]
        fields=d["statement_fields"]
        assert d["source_record_sha256"]==canonical_hash(r) and d["claim_fields_sha256"]==canonical_hash(fields)
        assert r["fuentes"]==d["listed_sources"] and all(v==r.get(k) for k,v in fields.items())
        refs=[reference(f) for f in r["fuentes"]]
        assert refs and all(refs),key
        first=d["one_verified_cited_object"]
        assert first["kind"]=="file" and any(v["sha256"]==first["sha256"] for v in refs)
        note=CASES.get(key) or str(fields["consecuencia"] or fields["prueba"] or fields["enunciado"])
        if note.startswith(("Véanse fuentes y citas","Véase la prueba","Se conserva el alcance","Ver las fuentes","Ver texto íntegro")):
            note=str(fields["enunciado"]).split("\n\n")[0]
        if not CASES.get(key) and fields["limitaciones"]:
            note+=" "+str(fields["limitaciones"])
        row=dict(disposition=IDS[key],location_note=note,source_table=dict(file=str(INDEX),sha256=primary,ordinal=n,record_sha256=canonical_hash(r)),
            original_recorded_status=fields["estado"],historical_statement=fields["enunciado"],historical_hypotheses=fields["hipotesis"],
            historical_domain=fields["universo"],historical_proof_locator=fields["prueba"],historical_conclusion=fields["consecuencia"],
            historical_limitations=fields["limitaciones"],historical_dependencies=fields["dependencias"],historical_reviews=fields["auditorias"],
            historical_sources=refs,verified_cited_object=first,new_proof_validation=False,public_theorem_mapping=False)
        if key in {"HIST-LEAN-FINAL","MONCOT-LOG-024861"}:
            row.update(article="main",tex_anchor="t:forest",lean_evidence="Main_ForestArchiveEntire",public_theorem_mapping=True,
                proof_chain=[proof("Main_ForestArchiveEntire","nominal"),proof("HalfEnergy","optimum")],
                public_passages=editions("main",[r"\label{t:forest}","49/2000"]))
            if key=="MONCOT-LOG-024861":
                assert Fraction(49,2000)<Fraction(24861,1000000)
        elif key=="MONCOT-CUT380":
            row.update(disposition="resultado publicado en la suite y expediente anterior",article="main",tex_anchor="sec:cheap-three-eightieths",lean_evidence="Main_HistoricalCheapComplete",public_theorem_mapping=True,
                proof_chain=[proof("Main_HistoricalCheapComplete","cut_three_eightieths")],
                public_passages=editions("main",[r"\label{sec:cheap-three-eightieths}","I=3/80"]))
        elif key=="MONEST-IS07":
            row.update(disposition="resultado publicado en la suite y expediente anterior",article="main",tex_anchor="sec:heavy-fibre",lean_evidence="Main_HistoricalAtomFibre",public_theorem_mapping=True,
                proof_chain=[proof("Main_HistoricalAtomFibre",n) for n in ("heavy_fibre","heavy_atom")],
                public_passages=editions("main",[r"\label{sec:heavy-fibre}","1183/60800"]))
        elif key=="MONEST-C5-ESTABILIDAD":
            row.update(article="rigidity",lean_evidence="Rigidity_SharpDeletion",public_theorem_mapping=True,
                proof_chain=[proof("Rigidity_RotationCore","deletion_radius"),proof("Rigidity_SharpDeletion","sharp_radius")],
                public_passages=editions("rigidity",["1/150","2/25"]))
        elif key=="MONEST-HIGMAN-SIMS":
            row.update(article="main",tex_anchor="sec:sdp",public_passages=editions("main",["1319/61250","7/400"]))
        elif key in {"HIST-CAND-2445","MONCOT-C02445-V2"}:
            row.update(article="main",tex_anchor="p:progress",public_passages=editions("main",[r"\label{p:progress}","489/20000"]))
        out[key]=row
    assert set(out)==set(IDS)
    return out
if __name__=="__main__":
    rows=monograph_cases()
    (OUT/"build/catalogue-monograph-concordance.json").write_bytes((json.dumps(rows,ensure_ascii=False,indent=2)+"\n").encode())
    print(len(rows),sum(len(d["historical_sources"]) for d in rows.values()))
