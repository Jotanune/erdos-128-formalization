"""Read the terminal receipts for the 83 campaigns in the frozen public cutoff."""
from hashlib import sha256
import json
from pathlib import PurePosixPath
from census import OUT

def cycle_sources(records,files):
    root=OUT.parent/"nexus_bound"
    previous=0
    data={}
    def read(rel):
        p=PurePosixPath(rel)
        assert not p.is_absolute() and ".." not in p.parts and p.parts[:2]==("proyecto","nexus_bound")
        assert not any("nexus_region4" in s.lower() or s.lower().startswith("round4_") for s in p.parts)
        local=root.joinpath(*p.parts[2:]).resolve()
        assert local.is_relative_to(root.resolve())
        payload=local.read_bytes()
        pin=files[rel]
        assert len(payload)==pin["bytes"] and sha256(payload).hexdigest()==pin["sha256"]
        return payload
    for n,rec in enumerate(records,1):
        key=rec["cycle"]
        assert key==f"B{n:02}"
        if n<=70:
            state,=[p for p in rec["evidence"] if p.endswith("/status_end.json")]
            terminal=json.loads(read(state))
            status=terminal["root_progress"]
            current=status["licensed_root_reductions"]
            assert current>=previous
            links=[]
            for item in rec["direct_lean_link_receipts"]:
                raw=read(item["source"])
                event=json.loads(read(item["receipt"]))
                check=event["verification"]
                assert event["licensed"] is True and check["verified"] is True and check["kind"]=="lean4"
                assert check["theorem"]==item["theorem"] and event["premises"]==item["premises"]
                assert check["source_sha256"]==sha256(raw).hexdigest() and item["theorem"] in raw.decode("utf-8-sig")
                links.append({**item,"source_sha256":check["source_sha256"],"receipt_sha256":files[item["receipt"]]["sha256"]})
            summary=dict(physical_evidence_kind="registro acumulado de reducciones con licencia",
                primary_location=state,primary_sha256=files[state]["sha256"],licensed_reductions=current,
                added_reductions=current-previous,root_connected_closed_count=status["root_connected_closed_count"],
                licensed_links=links)
            formal_events = []
            for rel in rec["evidence"]:
                name = PurePosixPath(rel).name
                if not name.endswith(".json") or not ("certify_receipt" in name or "link_receipt" in name):
                    continue
                event = json.loads(read(rel))
                typ = event["type"]
                assert typ in ("obligation_certification", "obligation_link")
                is_link = typ == "obligation_link"
                assert event["licensed" if is_link else "verified"] is True
                verification = event["verification"]
                assert verification["verified"] is True
                cert = event["certificate"]
                case = {
                    "path":rel, "sha256":files[rel]["sha256"], "type":typ, "event":event["event_ref"],
                    "verification_kind":event["verifier"],
                    "obligation":event["goal"] if is_link else event["obligation_key"],
                    "premises":event["premises"] if is_link else None,
                    "scope":verification.get("statement") or cert.get("scope")}
                if n in (23,24):
                    if is_link:
                        case["domain_split"] = cert["domain_proof"]
                        case["auxiliary_lean"] = {k:v for k,v in cert.items() if k.startswith("auxiliary_")}
                    else:
                        assert cert["scope"] == verification["statement"]
                        assert cert["conclusion"] == "beta(G,w) < 489/20000"
                        ceiling = "122031/5000000" if n==23 else "2443/100000"
                        assert "919/2500" in cert["conditional_ceiling"] and ceiling in cert["conditional_ceiling"]
                        case["degree_dependent_ceiling"] = cert["conditional_ceiling"]
                        case["degree_discharge"] = cert["degree_discharge"]
                        case["external_inputs_as_archived"] = cert["external"]
                        case["residual_frontier_at_event"] = event["closure"]["open_frontier"]
                        primary = []
                        current_dir = root / "cycles" / key.lower()
                        for relative, expected in cert["evidence_sha256"].items():
                            obj = (current_dir / relative).resolve()
                            assert (obj.is_relative_to(root.resolve()) or
                                    obj== (OUT.parent/".aporithm/research/PAPER_FORMALIZACION_ERDOS128/proof_audit/MAPA_COMPLETO_DE_LA_PRUEBA.md").resolve())
                            assert not any(part.lower()=="nexus_region4" or part.lower().startswith("round4_") for part in obj.parts)
                            raw = obj.read_bytes()
                            assert sha256(raw).hexdigest()==expected
                            primary.append({"path":obj.relative_to(OUT.parent).as_posix(),"bytes":len(raw),"sha256":expected})
                        case["verified_primary_objects"] = primary
                formal_events.append(case)
            assert sum(e["type"]=="obligation_link" for e in formal_events) == current-previous-(1 if n==1 else 0)
            summary["pinned_certification_and_link_events"] = formal_events
            if n==1:
                summary["initial_registered_reduction"] = 1
            if n==11:
                assert current>previous and "condicionada" in rec["source_summary"] and "siguen abiertos" in rec["source_summary"]
            previous=current
        else:
            report,=[p for p in rec["evidence"] if p.endswith(".md") and len(PurePosixPath(p).parts)==3]
            read(report)
            summary=dict(physical_evidence_kind="informe de relajación SDP y controles del cálculo",
                primary_location=report,primary_sha256=files[report]["sha256"])
        data[key]={**summary,"source_conclusion":rec["source_summary"],"register_extract":rec["register_excerpt"]}
    assert len(data)==83 and previous==23
    return data

if __name__=="__main__":
    d=json.loads((OUT.parent/"checkpoint4_audit/checkpoint4_manifest.json").read_bytes())
    rows=cycle_sources(d["nexus_cycles"],d["files"])
    print(len(rows),sum(r.get("added_reductions",0)>0 for r in rows.values()))
