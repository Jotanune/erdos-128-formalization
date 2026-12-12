import Rigidity_OccurrenceClass
open Finset
namespace SparseHalfSuite.Graphon
open Minimum PathStructure DegreeReduction
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I] {E : I→I→Prop} [DecidableRel E]

def ConnectedRows (E : I→I→Prop) : Prop:=∀ U : Finset I,U.Nonempty → Uᶜ.Nonempty → ∃ i∈U,∃ j∈Uᶜ,E i j

theorem closed_region_card (sy : Symmetric E) (tf : TriangleFree E) {k : ℕ} (hk : 0<k)
    (regular : ∀ i,(univ.filter (E i)).card=k) (U : Finset I) (non : U.Nonempty)
    (closed : ∀ i∈U,∀ j,E i j → j∈U) : 2*k≤U.card := by
  obtain ⟨i,hi⟩:=non
  obtain ⟨j,hj⟩:=card_pos.mp (by rw [regular];exact hk : 0<(univ.filter (E i)).card)
  have ij:=(mem_filter.mp hj).2
  have dj : Disjoint (univ.filter (E i)) (univ.filter (E j)):= disjoint_left.mpr
    (fun z hz h=>tf i j z ij (mem_filter.mp h).2 (sy (mem_filter.mp hz).2))
  have sub : (univ.filter (E i))∪(univ.filter (E j))⊆U := union_subset
    (fun x hx=>closed i hi x (mem_filter.mp hx).2)
    (fun x hx=>closed j (closed i hi j ij) x (mem_filter.mp hx).2)
  have bound:=card_le_card sub
  rw [card_union_of_disjoint dj,regular,regular] at bound;omega

theorem occurrence_connected (sy : Symmetric E) (tf : TriangleFree E) {k : ℕ} (hk : 0<k)
    (size : Fintype.card I=3*k) (regular : ∀ i,(univ.filter (E i)).card=k) : ConnectedRows E := by
  intro U yes no
  by_contra! cut
  have l:=closed_region_card sy tf hk regular U yes (by intro i hi j e;by_contra miss;exact cut i hi j (mem_compl.mpr miss) e)
  have r:=closed_region_card sy tf hk regular Uᶜ no (by
    intro i hi j edge;apply mem_compl.mpr;intro inU;exact cut j inU i hi (sy edge))
  have sum:=card_add_card_compl U;omega
end
end SparseHalfSuite.Graphon
#print axioms SparseHalfSuite.Graphon.closed_region_card
#print axioms SparseHalfSuite.Graphon.occurrence_connected
