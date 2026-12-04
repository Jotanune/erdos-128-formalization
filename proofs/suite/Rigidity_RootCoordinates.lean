import Inertia_InducedPath
import Model_Clebsch
open Finset
namespace SparseHalfSuite.FiveNeighbours
open PathStructure
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I] (E : I→I→Prop) [DecidableRel E]

def neighbors (r : I) := univ.filter (E r)
def trace (r i : I) := neighbors E r ∩ neighbors E i
def coords (r i : I) : Finset I :=
  if i=r then ∅ else if E r i then {i} else trace E r i

omit [DecidableEq I] in
theorem mem_neighbors {r i : I} : i∈neighbors E r ↔ E r i := by simp [neighbors]
theorem mem_trace {r i j : I} : j∈trace E r i ↔ E r j ∧ E i j := by simp [trace,mem_neighbors]

structure Strong where
  sym : Symmetric E
  loop : Irreflexive E
  triangle : TriangleFree E
  degree : ∀ i,(neighbors E i).card=5
  pairs : ∀ r i,r≠i → ¬E r i → (trace E r i).card=2

theorem coords_subset (r i : I) : coords E r i⊆neighbors E r := by
  unfold coords
  split_ifs with h e
  · exact empty_subset _
  · simpa using (mem_neighbors E).mpr e
  · exact inter_subset_left

theorem coords_size (H : Strong E) (r i : I) : (coords E r i).card =
    if i=r then 0 else if E r i then 1 else 2 := by
  unfold coords
  split_ifs with h e
  · simp
  · simp
  · exact H.pairs r i (Ne.symm h) e

theorem trace_unique (H : Strong E) {r x y : I} (xr : x≠r) (yr : y≠r)
    (xn : ¬E r x) (same : trace E r x=trace E r y) : x=y := by
  classical
  by_contra xy
  obtain ⟨a,b,ab,eq⟩ := card_eq_two.mp (H.pairs r x (Ne.symm xr) xn)
  have both (u : I) (h : u∈trace E r x) : E r u ∧ E x u ∧ E y u :=
    ⟨(mem_trace E).mp h |>.1,(mem_trace E).mp h |>.2,(mem_trace E).mp (same ▸ h) |>.2⟩
  have ha := both a (by simp [eq])
  have hb := both b (by simp [eq])
  have noAB : ¬E a b := fun e=>H.triangle _ _ _ ha.1 e (H.sym hb.1)
  have two := H.pairs a b ab noAB
  have sub : ({r,x,y} : Finset I)⊆trace E a b := by
    intro i hi
    simp only [mem_insert,mem_singleton] at hi
    rcases hi with h|h|h <;> subst i
    · exact (mem_trace E).mpr ⟨H.sym ha.1,H.sym hb.1⟩
    · exact (mem_trace E).mpr ⟨H.sym ha.2.1,H.sym hb.2.1⟩
    · exact (mem_trace E).mpr ⟨H.sym ha.2.2,H.sym hb.2.2⟩
  have three := card_le_card sub
  simp [xr.symm,yr.symm,xy,two] at three

theorem coords_injective (H : Strong E) (r : I) : Function.Injective (coords E r) := by
  intro i j same
  have card := congrArg Finset.card same
  rw [coords_size E H,coords_size E H] at card
  by_cases ir : i=r <;> by_cases jr : j=r <;> by_cases ri : E r i <;> by_cases rj : E r j <;>
    simp_all [coords]
  exact trace_unique E H ir jr ri same

/-- Every edge between distance-two sites joins disjoint neighbor pairs. -/
theorem disjoint_pair_edge (H : Strong E) {r i j : I} (ij : E i j) :
    Disjoint (trace E r i) (trace E r j) := by
  refine disjoint_left.mpr ?_
  intro k hi hj
  exact H.triangle _ _ _ ij ((mem_trace E).mp hj).2 (H.sym ((mem_trace E).mp hi).2)

end
end SparseHalfSuite.FiveNeighbours
#print axioms SparseHalfSuite.FiveNeighbours.mem_neighbors
#print axioms SparseHalfSuite.FiveNeighbours.mem_trace
#print axioms SparseHalfSuite.FiveNeighbours.coords_subset
#print axioms SparseHalfSuite.FiveNeighbours.coords_size
#print axioms SparseHalfSuite.FiveNeighbours.trace_unique
#print axioms SparseHalfSuite.FiveNeighbours.coords_injective
#print axioms SparseHalfSuite.FiveNeighbours.disjoint_pair_edge
