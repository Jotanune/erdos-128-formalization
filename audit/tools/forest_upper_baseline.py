"""Specialize the original upper root to the three band tables, on the true topology."""
from collections import Counter
import json
from hashlib import sha256
from pathlib import Path
from forest_joint_panels import BASE, PACKAGE
from forest_archive_shape import shape

def generate():
    data=BASE/"build"
    mapping={}
    hashes={}
    offset={}; size=0
    for kind in ("guard","pure","neighbour"):
        path=data/f"forest-{kind}-groups.json";raw=path.read_bytes()
        hashes[path.name]=sha256(raw).hexdigest(); groups=json.loads(raw)["groups"]
        offset[kind]=size
        for k,r in enumerate(groups):
            for e in r["events"]:
                assert e not in mapping
                mapping[e]=size+k
            # The two subdivided variance cases belong to the independently proved lower root.
            for sub in r.get("subboxes",[]):
                assert sub["event"] in (198138,198139)
        size+=len(groups)
    path=data/"forest-inherited-geometry.json";raw=path.read_bytes();hashes[path.name]=sha256(raw).hexdigest()
    for r in json.loads(raw)["witnesses"]:
        assert r["event"] not in mapping
        mapping[r["event"]]=offset[r["family"]]+r["index"]
    _,top=shape()
    bound=2*top["root_leaves"][1]-1
    upper={e:v for e,v in mapping.items() if e<=bound}
    assert len(upper)>29000 and size==offset["neighbour"]+1033
    wire="/".join(str(upper[e]) if e in upper else "" for e in range(1,bound+1))
    ns="SparseHalfSuite.Cuts.Archive.Historical.UpperBaseline"
    proof="\n".join(["import Main_ForestArchiveFamilyBooks","import Main_ForestArchiveSelected","import Main_ForestArchiveAddresses","import Main_ForestArchiveInstance",
        "namespace "+ns,"open SparseHalfSuite.Cuts SparseHalfSuite.Forest",
        "def allRecords : Array CertifiedBox := outerBook ++ pureBook ++ neighbourBook",
        'def indices : String := "'+wire+'"',
        "def positions := decimalSlots indices",
        "def book (event : ℕ) : Option CertifiedBox := do",
        "  let i ← (positions[event-1]?).join","  allRecords[i]?",
        f"def verify := upperMeasured tape book {len(upper)}",
        "theorem accepted : verify=true:=by native_decide",
        "theorem physical {T : ℚ} (lo : bandBottom≤T) (hi : T≤bandTop) :",
        "    ∃ l r, readForest tape=some (l,r) ∧ r.count=98886 ∧",
        f"      r.inspect book (forestRoot true)=some {len(upper)} ∧",
        "      AllLeaves (fun box e => (book e).isSome=true→MixedBox (T:ℝ) box)",
        "        (forestRoot true) (r.partition (forestRoot true)) := by",
        "  exact measured_upper book counts accepted lo hi",
        "end "+ns,"#print axioms "+ns+".accepted","#print axioms "+ns+".physical",""])
    receipt=dict(archive=sha256(PACKAGE.read_bytes()).hexdigest(),topology=top["topology_sha256"],box_tables=hashes,
        families=offset,denominator=top["root_leaves"][1],selected=len(upper),refs=sha256(wire.encode()).hexdigest(),
        source=sha256(proof.encode()).hexdigest())
    return proof,receipt
if __name__=="__main__":
    proof,rec=generate()
    (BASE/"lean_suite/Main_ForestArchiveUpperBaseline.lean").write_bytes(proof.encode())
    (BASE/"build/forest-upper-baseline.json").write_bytes((json.dumps(rec,indent=2)+"\n").encode())
    print(rec["selected"],rec["denominator"])
