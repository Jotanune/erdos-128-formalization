"""Audit provenance and disjointness of the complete archived joint-row scan."""
from collections import Counter
from fractions import Fraction
from hashlib import sha256
import json

from forest_direct_subdivision import residual
from forest_joint_batches import BLOCK, FOLDER, inputs
from forest_joint_panels import BASE, joint_events


def scanned():
    pin = inputs()
    missing = {i for i, why, _ in residual() if why == "momentos_conjuntos"}
    events = [(i, box, event) for i, box, event in joint_events() if i in missing]
    assert len(events) == len(missing) == 20076
    counts = Counter()
    modes = Counter()
    blocks = {}
    true_ids = []
    for offset in range(0, len(events), BLOCK):
        chunk = events[offset:offset + BLOCK]
        block = offset // BLOCK
        path = FOLDER / f"{block:04}.json"
        data = path.read_bytes()
        ledger = json.loads(data)
        assert ledger["sources"] == pin and ledger["block"] == block and ledger["depth"] == 10
        assert ledger["inspected"] == [i for i, _, _ in chunk]
        passed = {row["event"]: row for row in ledger["rows"]}
        assert len(passed) == len(ledger["rows"]) and passed.keys() <= set(ledger["inspected"])
        group = Counter()
        for i, box, event in chunk:
            if i not in passed:
                continue
            row = passed[i]
            assert sha256(json.dumps(event, sort_keys=True).encode()).hexdigest() == row["archive_event_hash"]
            assert tuple(tuple(map(Fraction, pair)) for pair in row["region"]) == box
            assert row["coefficients"] == event["coefficients"] and row["fixed"] == event.get("upper_price", False)
            assert [Fraction(row["energy"]["base"][j]) for j in (5, 14)] == list(map(Fraction, event["ceilings"]))
            group["centered-fast" if event.get("fast") else "centered" if event.get("centered")
                  else "upper-cut" if event.get("upper_price") else "varying-cut"] += 1
            counts["energy_intervals"] += row["energy"]["n"]
            counts["degree_intervals"] += sum(map(len, row["grids"]))
            true_ids.append(i)
        assert dict(group) == ledger["modes"]
        modes.update(group)
        blocks[path.name] = sha256(data).hexdigest()
    assert len(set(true_ids)) == len(true_ids)
    return dict(sources=pin, inspected=len(events), passed=len(true_ids), inconclusive=len(events)-len(true_ids),
                arithmetic="fractions.Fraction", threshold_band=["49/2000-2^-40","49/2000"],
                modes=dict(modes), intervals=dict(counts), blocks=blocks, passed_events=true_ids)


if __name__ == "__main__":
    result = scanned()
    out = BASE/"build/forest-joint-scan.json"
    out.write_text(json.dumps(result, indent=2)+"\n", encoding="utf-8")
    print(result["inspected"], result["passed"], result["inconclusive"], result["intervals"], sha256(out.read_bytes()).hexdigest())
