"""Replay the catalogue's editorial decisions against the original rows and bilingual texts."""
import argparse
from collections import Counter
from functools import lru_cache
from hashlib import sha256
from pathlib import Path
import re

from census import CP, OUT, dump, read, sha
from catalogue_claim_register import verify_register
from catalogue_cycle_receipts import cycle_sources
from catalogue_primary_index import CHECKPOINT, COPY_FIELDS, canonical_hash
from pdf_coverage import ENV, clean
from pypdf import PdfReader
from catalogue_review_records import INDEX

RECEIPT = OUT / "build/catalogue-acceptance.json"
RECONCILIATION = OUT / "build/catalogue-reconciliation.json"
ARTICLES = {
    "main": "main_paper",
    "cayley": "companions/companion_01_cayley",
    "rigidity": "companions/companion_02_rigidity",
    "inertia": "companions/companion_03_inertia_structure",
}
UNREVIEWED = "pendiente de cotejo individual"


def digest(text):
    return sha256(text.encode("utf-8")).hexdigest()


def tex(article, lang):
    return f"{ARTICLES[article]}/{lang}/{article}_{lang}.tex"


def accepted(register=None):
    if register is None:
        register = read(RECONCILIATION)
    portable = verify_register()  # Reads the cited object of every card; checks each complete source index.
    assert register["portable_register"] == portable
    bank = read(OUT / portable["file"])
    originals = {"checkpoint": read(CHECKPOINT), "monograph": read(INDEX)["records"]}
    for origin, expected, spec in (("checkpoint", CHECKPOINT, 1274), ("monograph", INDEX, 2045)):
        source = register["primary_files"][origin]
        assert source["path"] == str(expected) and source["sha256"] == sha(expected)
        assert spec == len(originals[origin]) == source["records"]
    claims = {r["id"]: r for r in read(OUT / "build/provenance.json")["claims"]}

    @lru_cache(maxsize=8)
    def lines(article, lang):
        return (OUT / tex(article, lang)).read_text(encoding="utf-8").splitlines()

    @lru_cache(maxsize=8)
    def edition(article, lang):
        source = OUT / tex(article, lang)
        pdf = source.with_suffix(".pdf")
        aux = source.with_suffix(".aux").read_text(encoding="utf-8")
        labels = {key: (number, int(page)) for key, number, page in
                  re.findall(r"\\newlabel\{([^}]+)\}\{\{([^}]+)\}\{(\d+)\}", aux)}
        return {"source_sha256": sha(source), "pdf_sha256": sha(pdf)}, labels, PdfReader(pdf)

    @lru_cache(maxsize=256)
    def printed_page(article, lang, n):
        pdf = edition(article, lang)[2]
        return clean(pdf.pages[n-1].extract_text() or "")

    @lru_cache(maxsize=96)
    def numbered_marker(article, lang, label):
        content = lines(article, lang)
        needle = r"\label{" + label + "}"
        hits = [(i, s) for i, s in enumerate(content, 1)
                if needle in s.split("%", 1)[0]]
        assert len(hits) == 1, (article, lang, label, hits)
        n, line = hits[0]
        _, labels, pdf = edition(article, lang)
        number, page = labels[label]
        assert 1 <= page <= len(pdf.pages)
        info = dict(file=tex(article, lang), line=n, line_sha256=digest(line), label=label, typeset_label_page=page)
        if label in claims:
            assert claims[label]["doc"] == article and claims[label]["number"] == number
            env = re.search(r"\\begin\{(theorem|prop|lemma|cor)\}", line)[1]
            word = ENV[env][0 if lang == "en" else 1]
            heading = clean(word + number + ".")
            if heading not in printed_page(article, lang, page):
                pages = [i for i in range(max(1, page-1), min(page+1, len(pdf.pages))+1)
                         if heading in printed_page(article, lang, i)]
                assert len(pages) == 1, (article, lang, label, page)
                page = pages[0]
            info.update(printed_heading=word + " " + number, printed_heading_page=page)
        return info

    def verify_passage(article, lang, item):
        if not ("file" in item or "path" in item):
            assert set(item) == {"cut", "lottery"}
            return {k: verify_passage(article, lang, v) for k, v in sorted(item.items())}
        path = item.get("file", item.get("path"))
        assert path == tex(article, lang)
        content = lines(article, lang)
        if "lines" in item:
            positions = item["lines"]
            assert positions and len(positions) == len(item["passage_sha256"])
            for index, expected in zip(positions, item["passage_sha256"]):
                assert 1 <= index <= len(content) and canonical_hash(content[index-1]) == expected, (path, index)
            return item
        n = item["line"]
        assert 1 <= n <= len(content)
        markers = [key for key in ("text_sha256", "paragraph_sha256", "statement_sha256", "sha256") if key in item]
        assert len(markers) == 1
        body = content[n-1]
        if markers[0] == "sha256":  # The nine earlier cut thresholds refer to the whole numbered theorem.
            assert r"\label{t:forest}" in body
            terminus = next(i for i in range(n, len(content)) if r"\end{theorem}" in content[i])
            body = "\n".join(content[n-1:terminus+1])
        assert body.strip() and digest(body) == item[markers[0]], (path, n)
        return item

    selections = {}
    articles = Counter()
    seen = set()
    for row in register["entries"]:
        source = row["catalogue_primary_card"]
        origin, n = source["file"], source["ordinal"]
        assert 1 <= n <= len(originals[origin])
        raw = originals[origin][n-1]
        key = origin + "/" + row["id"]
        assert key not in seen and row["id"] == raw["id"] and source["record_sha256"] == canonical_hash(raw)
        seen.add(key)
        card_id = bank["rows"][key]
        assert row["portable_card"] == card_id
        card = bank["cards"][card_id]
        fields = ({k: raw[v] for k, v in COPY_FIELDS.items()} if origin == "checkpoint"
                  else {k: raw.get(k) for k in COPY_FIELDS})
        assert fields == card["statement_fields"] and fields["enunciado"]
        assert source["claim_fields_sha256"] == card["claim_fields_sha256"] == canonical_hash(fields)
        assert row["recorded_status"] == fields["estado"] and row["title"] == fields["nombre"]
        assert row["location_note"].strip() and row["disposition"] != UNREVIEWED
        assert row["disposition"].strip() and raw["fuentes"] and card["listed_sources"]
        archive = card["one_verified_cited_object"]
        assert re.fullmatch(r"[a-f0-9]{64}", archive["sha256"]) and archive["bytes"] > 0
        assert archive.get("member") or archive.get("path")
        article = row.get("article")
        assert article or not row.get("public_theorem_mapping")
        public = {}
        if article:
            label = row.get("tex_anchor")
            pointers = [k for k in ("primary_bilingual_paragraph", "public_passages", "locations") if k in row]
            assert label or pointers, key
            assert "anchor_number" in row
            assert row["anchor_number"] == (claims[label]["number"] if label in claims else None)
            if label in claims:
                assert claims[label]["doc"] == article, (card_id, label, article)
            for lang in ("en", "es"):
                pointers_checked = {}
                if label:
                    pointers_checked["label"] = numbered_marker(article, lang, label)
                for k in pointers:
                    assert set(row[k]) == {"en", "es"}
                    pointers_checked[k] = verify_passage(article, lang, row[k][lang])
                public[lang] = pointers_checked
            articles[article] += 1
        decision = {
            "disposition": row["disposition"], "scope": row["location_note"], "source_status": fields["estado"],
            "claim_fields_sha256": card["claim_fields_sha256"], "verified_source": archive,
            "article": article, "public_passages": public, "number": row.get("anchor_number"),
            "public_theorem_mapping_as_recorded": row.get("public_theorem_mapping"),
        }
        if card_id not in selections:
            selections[card_id] = decision
        else:
            assert selections[card_id] == decision, ("copy scope mismatch", key)

    assert seen == set(bank["rows"]) and set(selections) == set(bank["cards"])
    assert (len(seen), len(selections), register["exact_catalogue_copies"]) == (3319, 2046, 1273)
    counts = Counter(v["disposition"] for v in selections.values())
    assert dict(counts) == register["distinct_card_counts"]
    assert Counter(row["disposition"] for row in register["entries"]) == register["counts"]

    master = read(CP / "checkpoint4_manifest.json")
    assert register["checkpoint_manifest_sha256"] == sha(CP / "checkpoint4_manifest.json")
    sources = cycle_sources(master["nexus_cycles"], master["files"])
    cycles = register["cycles"]
    assert set(sources) == set(cycles) == {f"B{i:02}" for i in range(1, 84)}
    decisions = {}
    for key, original in zip(sources, master["nexus_cycles"]):
        cycle = cycles[key]
        assert original["cycle"] == key and cycle["archived_result"] == sources[key]
        assert original["applicability"] == cycle["source_scope"] and cycle["source_scope"].strip()
        assert original["evidence"] == cycle["evidence"] and cycle["evidence"]
        assert cycle["disposition"] != UNREVIEWED
        if cycle["main_anchor"]:
            locator = {lang: numbered_marker("main", lang, cycle["main_anchor"]) for lang in ("en","es")}
        else:
            p = cycle["private_primary"]
            rel = Path(p["file"]).parts
            assert rel[:4] == ("proyecto", "nexus_bound", "cycles", key.lower()) and ".." not in rel
            path = OUT.parent.joinpath(*rel[1:])
            assert sha(path) == p["sha256"]
            if p["file"] in master["files"]:
                assert p["sha256"] == master["files"][p["file"]]["sha256"]
            else:
                # The redirection within the nineteenth cycle postdates its strategist note.
                assert key == "B19" and p["file"] == "proyecto/nexus_bound/cycles/b19/b09/RESULTS.md"
                assert p["sha256"] == "072092d9caabfa3f7d3bded85701f9ec3cf21eb68db0c5269da660aa9b457f34"
            line = path.read_text(encoding="utf-8-sig").splitlines()[p["line"]-1]
            assert p["passage"] in line and digest(p["passage"]) == p["passage_sha256"]
            assert cycle["final_claim"] and not cycle["adds_global_result"]
            locator = {"private": p}
        decisions[key] = dict(disposition=cycle["disposition"], primary_sha256=sources[key]["primary_sha256"],
                              scope=cycle["source_scope"], locator=locator)

    linked = sum(bool(v["article"]) for v in selections.values())
    return {
        "complete_documentary_audit": True,
        "interpretation": "La disposición individual reproduce el alcance editorial. Una reserva, una recepción histórica o una remisión parcial conserva su alcance original.",
        "counts": {"source_rows":len(seen), "distinct_cards":len(selections), "identical_copies":len(seen)-len(selections),
                   "cards_with_verified_citation":portable["cards_with_byte_verified_citation"],
                   "cards_with_bilingual_public_locator":linked, "cards_with_private_disposition_only":len(selections)-linked,
                   "raw_rows_with_bilingual_locator_by_article":dict(articles), "cycles":len(decisions),
                   "cycles_with_bilingual_public_locator":sum("en" in d["locator"] for d in decisions.values()),
                   "cycles_with_private_locator":sum("private" in d["locator"] for d in decisions.values()),
                   "undisposed_rows":0},
        "source_sha256": {k:register["primary_files"][k]["sha256"] for k in originals},
        "editions": {article+"_"+lang: edition(article, lang)[0] for article in ARTICLES for lang in ("en","es")},
        "master_sha256":register["checkpoint_manifest_sha256"], "portable_card_sha256":portable["sha256"],
        "reconciliation_sha256":sha(RECONCILIATION),
        "dispositions_by_distinct_card":dict(counts), "cards":selections, "cycles":decisions,
    }


def verified(register=None):
    actual = accepted(register)
    assert read(RECEIPT) == actual, "Stale documentary acceptance receipt"
    return {"complete_documentary_audit": actual["complete_documentary_audit"], **actual["counts"],
            "receipt": RECEIPT.relative_to(OUT).as_posix(), "sha256": sha(RECEIPT)}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    if args.check:
        print(verified(), flush=True)
    else:
        result = accepted()
        dump(RECEIPT, result)
        print(result["counts"], flush=True)
