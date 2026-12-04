"""Reduce the first entry of the twelve-index catalogue to a real six-cycle."""
import json
from hashlib import sha256
from zipfile import ZipFile
from third_catalogue import graphs,PACKS,SUITE
from third_colour_tables import fs

def render():
    adj,patterns=graphs()[1]
    with ZipFile(PACKS/"lote-0030.zip") as archive:
        raw=archive.read("boundary_maximal_pattern_filter_r15_result.json")
    assert sha256(raw).hexdigest()=="e0cecac7cc766b1049912c1dab4ec7236a7af505719af484702e0b96807e1f91"
    record=json.loads(raw)["records"][0]
    assert record["H"]==1 and len(record["steps"])==24 and len(patterns)==33
    trap=[0]*33
    rep=[0,1,6,10,8,3]
    for step in record["steps"]:
        i,j=step["removed_pattern"],step["occurrence"]
        trap[i]=j
        s=set(patterns[i])
        assert j not in s and s.isdisjoint(adj[j]) and all(not s.isdisjoint(k) or not set(adj[j]).isdisjoint(k) for k in patterns)
    vec=lambda seq:"!["+ ",".join(map(str,seq))+"]"
    ns="SparseHalfSuite.Graphon.FirstOccurrence"
    base="Rigidity_HexagonIndex"
    src=["import Rigidity_OccurrenceColour","open Finset","namespace "+ns,"",
        "def neighbours : Fin 12→Pattern12 := "+vec(map(fs,adj)),
        "def pattern : Fin 33→Pattern12 := "+vec(map(fs,patterns)),
        "def representative : Fin 6→Fin 12 := "+vec(rep),
        "def trapIndex : Fin 33→Fin 12 := "+vec(trap),"",
        "theorem catalogue : patternCandidates neighbours⊆univ.image pattern := by decide +kernel",
        "theorem cycle_edges : ∀ i j,j∈({(i+1),(i-1)} : Finset (Fin 6)) ↔ representative j∈neighbours (representative i) := by decide +kernel","",
        "def certified (i : Fin 33) : Prop :=",
        "  (univ.filter (fun j=>representative j∈pattern i)).card=2 ∨",
        "    (trapIndex i∉pattern i ∧ pattern i≠neighbours (trapIndex i) ∧",
        "     ∀ k,¬Disjoint (pattern k) (pattern i) ∨ ¬Disjoint (pattern k) (neighbours (trapIndex i)))",
        "instance (i : Fin 33) : Decidable (certified i) := by unfold certified;infer_instance",
        "end "+ns,"#print axioms "+ns+".catalogue","#print axioms "+ns+".cycle_edges"]
    out={base:"\n".join(src)+"\n"}
    mod="Rigidity_HexagonTraps"
    src=["import "+base,"namespace "+ns]
    for i in range(33):
        src.append(f"theorem trap{i:02} : certified {i} := by decide +kernel")
    src+=["theorem certificate (i : Fin 33) : certified i := by","  fin_cases i"]
    src.extend(f"  · exact trap{i:02}" for i in range(33))
    src+=["end "+ns]+["#print axioms "+ns+"."+name for name in [*(f"trap{i:02}" for i in range(33)),"certificate"]]
    out[mod]="\n".join(src)+"\n"
    return out

if __name__=="__main__":
    for name,src in render().items():
        (SUITE/"lean_suite"/(name+".lean")).write_text(src,encoding="utf-8",newline="\n")

