"""Read the second Meringer graph and reconstruct its disjointness and exchange tables."""
from itertools import combinations
from third_catalogue import graphs, SUITE
from third_colour_tables import fs


def render():
    adjacency, pats = graphs()[2]
    pts = list(map(set, pats))
    base = [pts.index(set(row)) for row in adjacency]
    edges = [(i,j) for i,j in combinations(range(25),2) if pts[i].isdisjoint(pts[j])]
    forced = [(i,j) for i,j in edges if not any(k.isdisjoint(pts[i]) and k.isdisjoint(pts[j]) for k in pts)]
    assert len(edges) == 104 and len(forced) == 74
    pairs = [(1,11),(2,10),(3,13),(4,12),(7,24),(8,23),(16,19),(17,18)]
    left, right = zip(*pairs)
    def exchange(i,j):
        good = [k for k in pts[i]-pts[j] if all(v&pts[j] for m,v in enumerate(pts) if m!=i and k in v)]
        assert len(good)==1
        return good[0]
    vector = lambda seq: "!["+",".join(map(str,seq))+"]"
    ns = "SparseHalfSuite.Graphon.SecondOccurrence"
    src = ["import Rigidity_OccurrenceColour","open Finset","namespace "+ns,"",
           "def near : Fin 12→Pattern12 := "+vector(map(fs,adjacency)),
           "def pattern : Fin 25→Pattern12 := "+vector(map(fs,pats)),
           "def canonical : Fin 12→Fin 25 := "+vector(base),
           "def left : Fin 8→Fin 25 := "+vector(left),
           "def right : Fin 8→Fin 25 := "+vector(right),
           "def leftIndex : Fin 8→Fin 12 := "+vector(exchange(i,j) for i,j in pairs),
           "def rightIndex : Fin 8→Fin 12 := "+vector(exchange(j,i) for i,j in pairs),
           "def star (k : Fin 12) := univ.filter (fun i=>k∈pattern i)",
           "def meeting (S : Finset (Fin 25)) : Prop := ∀ i∈S,∀ j∈S,¬Disjoint (pattern i) (pattern j)",
           "instance (S) : Decidable (meeting S) := by unfold meeting;infer_instance",
           "def swapValid (a b : Fin 25) (k : Fin 12) : Prop := a∈star k ∧ b∉star k ∧ meeting (insert b ((star k).erase a))",
           "instance (a b k) : Decidable (swapValid a b k) := by unfold swapValid;infer_instance",
           "def forced (i j : Fin 25) : Prop := Disjoint (pattern i) (pattern j) ∧ ∀ k,¬(Disjoint (pattern i) (pattern k) ∧ Disjoint (pattern j) (pattern k))",
           "instance (i j) : Decidable (forced i j) := by unfold forced;infer_instance",
           "theorem catalogue : patternCandidates near⊆univ.image pattern := by decide +kernel",
           "theorem labels : Function.Injective pattern ∧ ∀ k,pattern (canonical k)=near k := by decide +kernel",
           "theorem distinct_sites : ∀ i,¬Disjoint (pattern i) (pattern i) := by decide +kernel",
           "theorem hub_unique : ∀ k,Disjoint (pattern 5) (pattern k) → Disjoint (pattern 15) (pattern k) → k=20 := by decide +kernel",
           "theorem special : canonical 3=5 ∧ canonical 7=15 ∧ (7:Fin 12)∉near 3 := by decide +kernel",
           "end "+ns]
    names = ["catalogue","labels","distinct_sites","hub_unique","special"]
    src.extend("#print axioms "+ns+"."+n for n in names)
    out={"Rigidity_SecondIndex":"\n".join(src)+"\n"}
    s=["import Rigidity_SecondIndex","open Finset","namespace "+ns]
    for i in range(8):
        s.append(f"theorem pair{i} : swapValid (left {i}) (right {i}) (leftIndex {i}) ∧ swapValid (right {i}) (left {i}) (rightIndex {i}) := by decide +kernel")
    s+=["theorem exchanges (i : Fin 8) : swapValid (left i) (right i) (leftIndex i) ∧ swapValid (right i) (left i) (rightIndex i) := by","  fin_cases i"]
    s.extend(f"  · exact pair{i}" for i in range(8))
    s+=["end "+ns]+["#print axioms "+ns+"."+n for n in [*(f"pair{i}" for i in range(8)),"exchanges"]]
    out["Rigidity_SecondSwaps"]="\n".join(s)+"\n"
    return out


if __name__=="__main__":
    for name,src in render().items():
        (SUITE/"build/math-drafts"/(name+".lean")).write_text(src,encoding="utf-8",newline="\n")

