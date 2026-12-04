"""Identify the source card for every row and check the wording of copied records.

These checks establish provenance and recorded status, not publication coverage
or independent mathematical acceptance.
"""
from collections import Counter
from functools import lru_cache
from hashlib import sha256
import json
from pathlib import Path
import re

from census import OUT
from catalogue_review_records import INDEX, reference

CHECKPOINT = OUT.parent / "Checkpoint1/02_RESULTADOS/catalogo.json"
COPY_FIELDS = {
    "nombre": "nombre", "enunciado": "enunciado", "hipotesis": "hipotesis",
    "consecuencia": "conclusion", "universo": "objeto_y_dominio",
    "prueba": "argumento_o_localizador", "dependencias": "dependencias_en_este_catalogo",
    "limitaciones": "obstaculo", "auditorias": "auditoria", "estado": "estado",
}
METHOD = "barrera de método cotejada en el texto primario"
LOCATOR = "remisión documental sin enunciado matemático"
EXPERIMENT = "experimento histórico con alcance expreso"
CANDIDATE = "obligación pendiente en el expediente de origen"
RETRACTED = "fallo preciso documentado en el expediente"
OUTCOME_KEYS = {
    "experimento numérico": EXPERIMENT, "experimento reproducido": EXPERIMENT,
    "EXPERIMENTAL_CON_CONTROLES_EXACTOS": EXPERIMENT, "EXPERIMENTAL_NO_CIERRE": EXPERIMENT,
    "conjetura de trabajo": CANDIDATE, "conjeturas del artículo": CANDIDATE,
    "formulación abierta, sin demostración formal": CANDIDATE,
    "FIRST_PRECISE_GAP": RETRACTED, "REFUTADO_ENUNCIADO_DE_PRUEBA": RETRACTED,
}

def canonical_hash(obj):
    raw = json.dumps(obj, ensure_ascii=False, sort_keys=True, separators=(",", ":")).encode()
    return sha256(raw).hexdigest()

def digest(path):
    return sha256(path.read_bytes()).hexdigest()

@lru_cache(maxsize=64)
def lines(path):
    return Path(path).read_text(encoding="utf-8-sig").splitlines()

def barrier(record):
    if record.get("nivel_editorial") != "BARRERA_O_LOCALIZADOR_HISTORICO":
        return None
    status = record["estado"]
    assert status in {"BARRERA_DOCUMENTADA_EN_FUENTE", "LOCALIZADOR_HISTORICO"}
    clauses = set(record["enunciado"].strip().split("\n\n"))
    witnesses = {}
    mentions = []
    for ref in record["fuentes"]:
        loc = re.fullmatch(r"línea (\d+) \(([^)]+)\)", ref.get("localizador", ""))
        if not loc:
            continue
        p = reference(ref)
        if not p or Path(p["path"]).suffix.lower() not in {".md", ".txt"}:
            continue
        body = lines(p["path"])
        index = int(loc[1]) - 1
        if not 0 <= index < len(body):
            continue
        if record["nombre"] in body[index]:
            mentions.append({**p, "line": index + 1, "line_sha256": canonical_hash(body[index])})
        first = max(0, index - 1)
        nearby = "\n".join(body[first:index+60])
        for clause in clauses - witnesses.keys():
            offset = nearby.find(clause)
            if offset >= 0:
                witnesses[clause] = {**p, "line": first + 1 + nearby[:offset].count("\n"),
                                     "passage_sha256": canonical_hash(clause)}
    if status == "BARRERA_DOCUMENTADA_EN_FUENTE":
        # Every paragraph, even a repeated or multi-line paragraph, occurs at
        # the named primary locator in a file with its original byte digest.
        assert clauses == witnesses.keys(), record["id"]
        checked = [witnesses[k] for k in sorted(witnesses)]
        return dict(disposition=METHOD, text_witnesses=checked, primary_document=checked[0]["path"],
                    primary_sha256=checked[0]["sha256"], location_note=(
                        "Todos los párrafos de la ficha coinciden con pasajes del expediente identificado. "
                        "El alcance es la obstrucción del método descrito."))
    assert record["enunciado"] == "Remisión a los localizadores. Requiere lectura del expediente."
    assert mentions, record["id"]
    return dict(disposition=LOCATOR, text_witnesses=mentions, primary_document=mentions[0]["path"],
                primary_sha256=mentions[0]["sha256"], location_note=(
                    "La fuente contiene el identificador citado. La propia ficha se declara una remisión."))

def signed_status(record):
    status = record["estado"]
    if status not in OUTCOME_KEYS:
        return None
    limit = record.get("limitaciones") or record.get("auditorias")
    if not limit:
        return None
    # Prefer the proof/audit itself; the imported master catalogue is not a
    # second primary witness for its own status.
    for ref in record["fuentes"]:
        name = ref.get("ruta_snapshot") or ref.get("ruta") or ""
        if name.lower().endswith("catalogo.json"):
            continue
        p = reference(ref)
        if p and p.get("locator"):
            return dict(disposition=OUTCOME_KEYS[status], primary_document=p["path"],
                        primary_sha256=p["sha256"], historical_limits=limit,
                        location_note=f'{status}. {p["locator"]}', historical_sources=[p])
    return None

@lru_cache(maxsize=4)
def archived_nodes(path):
    return json.loads(Path(path).read_bytes())


def dependency_node(record):
    for ref in record["fuentes"]:
        locator = ref.get("localizador") or ""
        m = re.fullmatch(r"Objeto ([^,]+), estado original (.+)", locator)
        if not m or Path(ref.get("ruta") or "").name != "nodos.json":
            continue
        pinned = reference(ref)
        assert pinned, record["id"]
        node = archived_nodes(pinned["path"])[m[1]]
        assert (node["id"],node["estado"],node["nombre"]) == (m[1],m[2],record["nombre"])
        same = {
            "statement":record.get("enunciado")==node["nombre"],
            "premises":record.get("dependencias")==node.get("premisas",[]),
            "scope":record.get("consecuencia")==node.get("obligacion"),
        }
        pair = None
        name = node.get("prueba_y_alcance","")
        if name:
            pair = next((pin for r in record["fuentes"] if Path(r.get("ruta") or "").name==name
                         and (pin:=reference(r))), None)
        out = {"dependency_register_node":{
            "register":pinned, "selector":m[1], "original_status":m[2],
            "node_sha256":canonical_hash(node), "recorded_statement":node["nombre"],
            "recorded_premises":node.get("premisas",[]), "recorded_scope":node.get("obligacion"),
            "literal_correspondences":same, "named_proof_object":pair}}
        # A recorded refutation is the outcome of that specific method. Demand
        # exact agreement on statement, premises, and stated scope. A more
        # precise subsequent case is still a different mathematical statement.
        if node["estado"] == "REFUTADO" and all(same.values()):
            if pair is None and m[1] == "NG-DIAGONAL":
                pair = next(reference(r) for r in record["fuentes"] if Path(r["ruta"]).name=="AUDITORIA_RUTA.md")
            assert pair, m[1]
            out.update(disposition="refutación del método registrada en el expediente original",
                       primary_document=pair["path"], primary_sha256=pair["sha256"],
                       location_note=node["obligacion"], historical_status=m[2])
        if m[1]=="NG-ANCLA-EXTERIOR" and node["estado"]=="REFUTADO":
            # The register discusses a perturbed Clebsch graph. The later
            # catalogue explicitly uses the uniform graph and carries a second
            # feasible half of cost 1/64. Both stronger numerical facts are in
            # the named primary proof, in a different paragraph of that proof.
            assert pair
            body = lines(pair["path"])
            anchors = [(i+1,line) for i,line in enumerate(body) if line.startswith("**NG-ANCLA-EXTERIOR.**")]
            (ln,paragraph), = anchors
            assert all(t in paragraph for t in ("En Clebsch uniforme toda mitad", "para cualquier arista orientada",
                                                 "3/128>1/50", "seis sitios", "6/256", "ocho sitios y cuatro aristas", "1/64"))
            assert "3/128>1/50" in record["enunciado"] and "1/64" in record["enunciado"]
            out.update(disposition="refutación del método registrada en el expediente original",
                       primary_document=pair["path"], primary_sha256=pair["sha256"],
                       primary_passage={"line":ln,"sha256":canonical_hash(paragraph)},
                       location_note="En Clebsch uniforme se cuantifica sobre toda arista orientada y toda mitad con ambas vecindades fijadas. El mínimo bajo esta regla es 3/128 y la otra mitad física exhibida cuesta 1/64. El párrafo siguiente trata por separado la perturbación.",
                       historical_status=m[2])
        return out
    return {}


def source_registry():
    first = json.loads(CHECKPOINT.read_bytes())
    second = json.loads(INDEX.read_bytes())["records"]
    old = {r["id"]:r for r in first}
    assert len(old) == len(first) == 1274 and len(second) == 2045
    lookup = {}
    def store(origin, path, ordinal, r, fields):
        key = (origin, r["id"])
        assert key not in lookup
        lookup[key] = dict(file=path, ordinal=ordinal, record_sha256=canonical_hash(r),
                           claim_fields_sha256=canonical_hash(fields))
    for j, r in enumerate(first, 1):
        fields = {k:r[v] for k,v in COPY_FIELDS.items()}
        store("Checkpoint1","checkpoint",j,r,fields)
    copied = {}
    statuses = {}
    for j, r in enumerate(second, 1):
        fields = {k:r.get(k) for k in COPY_FIELDS}
        store("monografía","monograph",j,r,fields)
        historical = r.get("id_historico")
        if historical in old and r["id"] == "HIST-" + historical:
            # Require literal equality of every textual and structured field.
            original = old[historical]
            assert all(k in r and r[k] == original[v] for k,v in COPY_FIELDS.items())
            assert lookup[("Checkpoint1",historical)]["claim_fields_sha256"] == lookup[("monografía",r["id"])]["claim_fields_sha256"]
            copied[r["id"]] = historical
        outcome = {**dependency_node(r), **(barrier(r) or signed_status(r) or {})}
        if outcome:
            statuses[r["id"]] = outcome
    assert len(lookup) == 3319 and len(copied) == 1273
    return lookup, copied, statuses, {
        "checkpoint":{"path":str(CHECKPOINT),"sha256":digest(CHECKPOINT),"records":len(first),"selector":"array[ordinal-1]"},
        "monograph":{"path":str(INDEX),"sha256":digest(INDEX),"records":len(second),"selector":"records[ordinal-1]"},
        "canonical_row_encoding":"UTF-8 JSON, sorted keys, compact separators, literal Unicode, SHA-256",
        "verified_copy_fields":COPY_FIELDS,
        "distinct_mathematical_records_are_not_inferred_from_unequal_cards":True,
    }

if __name__=="__main__":
    lookup, copied, statuses, families=source_registry()
    print(len(lookup), len(copied), Counter(r.get("disposition", "expediente enlazado") for r in statuses.values()))
