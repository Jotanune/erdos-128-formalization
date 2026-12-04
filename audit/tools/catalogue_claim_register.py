"""Private, portable register of historical statements and the exact scope of cited reviews.

The original indexes and the published-coverage table are independent. Named
review receipts attest the existence of the two referenced archival objects,
with their original bytes; an observed hash citation adds a link between them.
None of these checks supplies a missing mathematical proof.
"""
from collections import defaultdict
from hashlib import sha256
from pathlib import Path, PurePosixPath
import re
from zipfile import ZipFile
import json

from catalogue_primary_index import CHECKPOINT, COPY_FIELDS, canonical_hash
from catalogue_review_records import INDEX, allowed_locations, reference
from census import OUT


OUTPUT = OUT / "build/catalogue-claim-cards.json"


def audit_pairs(first):
    refs = defaultdict(dict)
    reviews = {}
    seen = set()
    for card in first:
        pairs = card["revisiones_con_alcance"]
        if not pairs:
            continue
        reviews[card["id"]] = pairs
        for pair in pairs:
            seen.add(pair["documento_de_revision"]["sha256"])
            for name in ("fuente_contrastada", "documento_de_revision"):
                ref = pair[name]
                which = (ref["bytes"], ref["sha256"])
                previous = refs[ref["lote"]].setdefault(ref["ruta"], which)
                assert previous == which
    texts = {}
    for lot, members in sorted(refs.items()):
        assert PurePosixPath(lot).name == lot and lot.startswith("lote-") and lot.endswith(".zip")
        with ZipFile(CHECKPOINT.parents[1] / "01_INVENTARIO/copias" / lot) as archive:
            for member, (length, expected) in sorted(members.items()):
                parts = PurePosixPath(member).parts
                assert not any(p.lower() in {"..", "nexus_region4"} or p.lower().startswith("round4_") for p in parts)
                with archive.open(member) as stream:
                    content = stream.read()
                assert len(content) == length and sha256(content).hexdigest() == expected, member
                if expected in seen:
                    texts[expected] = content.lower()
    result = {}
    for key, pairs in reviews.items():
        events = []
        for pair in pairs:
            paper = pair["fuente_contrastada"]["sha256"]
            audit = pair["documento_de_revision"]["sha256"]
            assert paper != audit and pair["alcance_y_limite"].strip()
            events.append({
                **pair,
                "inputs_verified_by_size_and_sha256": True,
                "review_contains_full_source_sha256": paper.encode("ascii") in texts[audit],
                "catalogue_version_field_contains_full_source_sha256": paper in pair["version_auditada"].lower(),
            })
        result[key] = events
    return result


def one_cited_object(first, second, originals):
    # A primary document may be shared by hundreds of cards. Pick the least
    # expensive declared source for each to keep independent replays light.
    result = {}
    lots = defaultdict(dict)
    for card in first:
        candidates = sorted(card["fuentes"], key=lambda ref:ref["bytes"])
        ref = candidates[0]
        member, lot = ref["ruta"], ref["lote"]
        key = "checkpoint/" + card["id"]
        result[key] = {"kind":"zip_member", "archive":lot, "member":member,
                       "bytes":ref["bytes"], "sha256":ref["sha256"], "source_id":ref["id"]}
        entry = (ref["bytes"], ref["sha256"])
        assert lots[lot].setdefault(member, entry) == entry
    for lot, members in lots.items():
        assert PurePosixPath(lot).name == lot and lot.startswith("lote-") and lot.endswith(".zip")
        with ZipFile(CHECKPOINT.parents[1] / "01_INVENTARIO/copias" / lot) as archive:
            for member, (length, expected) in members.items():
                parts = PurePosixPath(member).parts
                assert not any(p.lower() in {"..", "nexus_region4"} or p.lower().startswith("round4_") for p in parts)
                with archive.open(member) as stream:
                    blob = stream.read()
                assert len(blob) == length and sha256(blob).hexdigest() == expected, member
    for card in second:
        old = card.get("id_historico")
        if old in originals and card["id"] == "HIST-" + old:
            continue
        choices = []
        for pos, ref in enumerate(card["fuentes"]):
            if not re.fullmatch(r"[a-fA-F0-9]{64}", ref.get("sha256","")):
                continue
            sizes = [p.stat().st_size for p in allowed_locations(ref)]
            if sizes:
                choices.append((min(sizes), pos, ref))
        key = "monograph/" + card["id"]
        for size, pos, ref in sorted(choices, key=lambda x:(x[0],x[1])):
            item = reference(ref)
            if item:
                result[key] = {"kind":"file", **item, "bytes":Path(item["path"]).stat().st_size}
                break
        if key not in result:
            raise ValueError(f"{key}: no digest-matched cited document")
    return result


def make_register():
    first = json.loads(CHECKPOINT.read_bytes())
    second = json.loads(INDEX.read_bytes())["records"]
    pairs = audit_pairs(first)
    originals = {r["id"]:r for r in first}
    objects = one_cited_object(first, second, originals)
    cards = {}
    rows = {}
    def append(key, data, fields, sources):
        cards[key] = {
            "statement_fields": fields, "claim_fields_sha256": canonical_hash(fields),
            "listed_sources": sources, "source_record_sha256": canonical_hash(data),
            "one_verified_cited_object": objects[key],
        }
    for card in first:
        key = "checkpoint/" + card["id"]
        append(key, card, {k:card[v] for k,v in COPY_FIELDS.items()}, card["fuentes"])
        if card["id"] in pairs:
            cards[key]["archived_scoped_reviews"] = pairs[card["id"]]
        rows[key] = key
    for card in second:
        key = "monograph/" + card["id"]
        old = card.get("id_historico")
        is_copy = old in originals and card["id"] == "HIST-" + old
        fields = {k:card.get(k) for k in COPY_FIELDS}
        if is_copy:
            target = "checkpoint/" + old
            assert fields == cards[target]["statement_fields"]
        else:
            append(key, card, fields, card["fuentes"])
            target = key
        rows[key] = target
    assert len(rows) == 3319 and len(cards) == 2046 and set(rows.values())==set(cards)
    assert objects.keys()==cards.keys()
    events = [e for v in pairs.values() for e in v]
    return {
        "source_indexes": {
            "checkpoint":{"file":str(CHECKPOINT),"sha256":sha256(CHECKPOINT.read_bytes()).hexdigest()},
            "monograph":{"file":str(INDEX),"sha256":sha256(INDEX.read_bytes()).hexdigest()}},
        "interpretation": (
            "Transcripción privada de los enunciados, hipótesis, consecuencias, ámbito, argumentos o "
            "localizadores, dependencias, límites y recepción consignados en las fuentes. Los estados "
            "son históricos. Cada dictamen asociado conserva el alcance y la versión consignados. "
            "La atribución de un resultado a un artículo de la suite se documenta por separado."),
        "archived_reviews": {
            "cards_with_named_review":len(pairs), "source_review_pairs":len(events),
            "distinct_review_documents":len({e["documento_de_revision"]["sha256"] for e in events}),
            "pairs_with_full_source_digest_in_original_review":sum(e["review_contains_full_source_sha256"] for e in events),
            "pairs_with_full_source_digest_in_original_catalogue_version_field":sum(e["catalogue_version_field_contains_full_source_sha256"] for e in events)},
        "cards_with_at_least_one_byte_verified_citation":len(objects),
        "source_fields":COPY_FIELDS, "rows":rows, "cards":cards,
    }


def serialized(register):
    return (json.dumps(register, ensure_ascii=False, sort_keys=True, separators=(",",":"))+"\n").encode()


def verify_register():
    register = make_register()
    expected = serialized(register)
    assert OUTPUT.read_bytes() == expected, "stale archived statement/receipt register"
    return {
        "file":OUTPUT.relative_to(OUT).as_posix(), "sha256":sha256(expected).hexdigest(),
        "distinct_source_cards":len(register["cards"]), "source_rows":len(register["rows"]),
        "cards_with_byte_verified_citation":register["cards_with_at_least_one_byte_verified_citation"],
        **register["archived_reviews"],
    }


if __name__ == "__main__":
    register = make_register()
    OUTPUT.write_bytes(serialized(register))
    print(register["archived_reviews"])
