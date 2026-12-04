"""Lift the single and bisected residual boxes to terminal addresses of the original tree."""
from pathlib import Path
import json
from hashlib import sha256
from forest_vector_last import BASE, HUB, LAST, event_ids, index
from forest_joint_tables import const

PAIR = "Main_ForestArchiveLastShelf"

def inventory():
    modules, rows = index()
    original = event_ids()
    by_event = {}
    for (event, side), address in rows.items():
        by_event.setdefault(event, {})[side] = address
    assert set(by_event) <= original
    return modules, by_event

def reference(mod, modules):
    strong, _, count = map(int, mod.removeprefix("Main_ForestVectorLast").split("_"))
    declaration = modules[mod]
    namespace = declaration.rsplit(".", 1)[0]
    return f"vectorBook {str(bool(strong)).lower()} {namespace}.tape {count} {declaration}"

def pieces():
    modules, by_event = inventory()
    pairs = sorted((e, d) for e, d in by_event.items() if set(d) == {"left","right"})
    assert len(pairs) == 28
    for first in range(0,len(pairs),7):
        mod=PAIR+str(first//7)
        ns="SparseHalfSuite.Cuts.Archive.Historical.LastPairs"+str(first//7)
        yield mod,ns,*piece_source(modules,pairs[first:first+7],ns)

def piece_source(modules,pairs,namespace):
    used = sorted({mod for _, d in pairs for mod, _ in d.values()})
    code = ["import Main_ForestArchiveVectorBook", *("import "+mod for mod in used),
            "namespace "+namespace,
            "open SparseHalfSuite.Cuts SparseHalfSuite.Forest"]
    for mod in used:
        code.append(f"private def b{used.index(mod)} := {reference(mod, modules)}")
    expressions = []
    for e, addresses in pairs:
        src = json.loads((LAST/f"{e}.json").read_bytes())
        axis = src["tree"]["axis"]
        assert src["event"] == e and axis in range(4)
        parent = const(x for side in src["box"] for x in side)
        gets = []
        for hand in ("left","right"):
            mod, offset = addresses[hand]
            gets.append(f"(b{used.index(mod)}[{offset}]?)")
        expressions.append(f"pairInto {parent} {axis} {' '.join(gets)}")
    code += ["def shelf : Array CertifiedBox :=\n  " + " ++\n  ".join(expressions),
             f"theorem exactPairs : shelf.size={len(pairs)}:=by native_decide",
             "end "+namespace,
             "#print axioms "+namespace+".exactPairs", ""]
    return "\n".join(code), [e for e, _ in pairs]

def pair_spec():
    part=list(pieces())
    namespace="SparseHalfSuite.Cuts.Archive.Historical.LastPairs"
    code=[*("import "+mod for mod,_,_,_ in part),"namespace "+namespace,
          "def shelf : Array CertifiedBox := "+" ++ ".join(ns+".shelf" for _,ns,_,_ in part),
          "theorem exactPairs : shelf.size=28:=by",
          "  simp only [shelf,Array.size_append,"+",".join(ns+".exactPairs" for _,ns,_,_ in part)+"]",
          "end "+namespace,"#print axioms "+namespace+".exactPairs",""]
    return "\n".join(code),[e for _,_,_,events in part for e in events]

def catalogs():
    modules, by_event = inventory()
    assert len(by_event)==590 and all(set(d) in ({""},{"left","right"}) for d in by_event.values())
    single = {}
    for e, rows in by_event.items():
        if "" in rows:
            mod, idx = rows[""]
            single.setdefault(mod, []).append((e,idx))
    assert sum(map(len,single.values())) == 562
    for mod, events in sorted(single.items()):
        yield mod, reference(mod, modules), sorted(events)
    src, events = pair_spec()
    assert (HUB/(PAIR+".lean")).read_bytes()==src.encode()
    rec=json.loads((HUB/"receipts"/(PAIR+".json")).read_bytes())
    assert sha256(src.encode()).hexdigest()==rec["source"] and sha256((HUB/(PAIR+".olean")).read_bytes()).hexdigest()==rec["olean"]
    yield PAIR, "SparseHalfSuite.Cuts.Archive.Historical.LastPairs.shelf", list(zip(events, range(len(events))))

if __name__=="__main__":
    src, events = pair_spec()
    path = HUB/(PAIR+".lean")
    if path.exists(): assert path.read_bytes()==src.encode()
    else: path.write_bytes(src.encode())
    print(PAIR,len(events))
