"""Cross-check every archived marked-neighbourhood, variance and covariance leaf."""
from collections import Counter, defaultdict
from fractions import Fraction as F
import hashlib
import json
from forest_guard_boxes import BASE,read_boxes
from forest_neighbour_tables import generate

def validate(modules):
    source=BASE/"build/forest-neighbour-boxes.json"
    enclosing=BASE/"build/forest-neighbour-groups.json"
    original=read_boxes({"vecindad","varianza","covarianza"},lambda _: (0,1))
    inputs={v["event"]:v for v in original["rows"]}
    actual=json.loads(source.read_bytes())
    data=json.loads(enclosing.read_bytes())
    assert original["certificate_sha256"]==actual["certificate_sha256"]==data["certificate_sha256"]
    assert hashlib.sha256(source.read_bytes()).hexdigest()==data["geometry_sha256"]
    direct={row["event"]:row for row in actual["rows"]}
    split={row["event"]:row for row in data["split_leaves"]}
    assert direct.keys().isdisjoint(split) and direct.keys()|split.keys()==inputs.keys()
    for k,row in inputs.items():
        saved=(direct if k in direct else split)[k]
        assert saved["box"]==row["box"] and saved["reason"]==row["reason"]
    hits=set();parts=defaultdict(list)
    def box(src):
        return tuple(tuple(map(F,interval)) for interval in src)
    def inside(child,outer):
        return len(child)==len(outer)==4 and all(l<=a<=b<=h for (a,b),(l,h) in zip(child,outer))
    for group in data["groups"]:
        outer=box(group["box"])
        for event in group["events"]:
            assert event not in hits and event in direct and inside(box(inputs[event]["box"]),outer)
            hits.add(event)
        for sub in group["subboxes"]:
            event=sub["event"]
            assert event in split
            child=list(box(inputs[event]["box"]))
            child[1]=tuple(map(F,sub["interval"]))
            assert inside(child,outer)
            parts[event].append(child[1])
    assert hits==set(direct) and set(parts)==set(split)
    for k,sub in parts.items():
        a,b=box(inputs[k]["box"])[1]
        assert sorted(sub)==[(a,(a+b)/2),((a+b)/2,b)]
    for mod,table in generate(False).items():
        assert table["source_sha256"]==modules[mod]["source"] and set(table["declarations"])==set(modules[mod]["declarations"])
    assert "SparseHalfSuite.ForestNeighbourAccepted.physical_exclusion" in modules["Main_ForestNeighbourAccepted"]["declarations"]
    assert len(inputs)==data["leaf_count"]==19199 and len(data["groups"])==data["group_count"]==1033
    return dict(leaves=len(inputs), boxes=len(data["groups"]),original_leaf_tags=dict(Counter(r["reason"] for r in inputs.values())),split_events=sorted(split))

