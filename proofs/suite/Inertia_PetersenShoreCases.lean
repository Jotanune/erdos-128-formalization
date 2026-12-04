import Inertia_PetersenLargeShores
import Inertia_PetersenStarHalf
open Finset R3Spectral
namespace SparseHalfSuite.PetersenPieces
open FiniteCheck Cuts
noncomputable section
variable {I J : Type} [Fintype I] [Fintype J]

theorem pull_capacities (e : J≃I) {w : V I} (h : capacities w) : capacities (w ∘ e) :=
  ⟨fun j=>h.1 (e j),(e.sum_comp w).trans h.2⟩

theorem single_shore_half [Nonempty I] [Subsingleton I] (table : CubicPanelCensus)
    {A : M ((I⊕J)×Fin 10)} {E : (I⊕J)→(I⊕J)→Prop} (model : Completed A E)
    (right : ∀ j k : J,¬E (.inr j) (.inr k)) {w : V (I⊕J)} (law : capacities w) : goodHands A w := by
  classical
  let u : Unit≃I := {
    toFun := fun _=>Classical.arbitrary I
    invFun := fun _=>()
    left_inv := fun _=>Subsingleton.elim _ _
    right_inv := fun _=>Subsingleton.elim _ _ }
  let e := Equiv.sumCongr u (Equiv.refl J)
  apply goodHands_reindex e
  exact star_half table (model.pull e e.injective) right (pull_capacities e law)

theorem ordered_shores_half (table : CubicPanelCensus)
    {A : M ((I⊕J)×Fin 10)} {E : (I⊕J)→(I⊕J)→Prop} (model : Completed A E)
    (left : ∀ i k : I,¬E (.inl i) (.inl k)) (right : ∀ j k : J,¬E (.inr j) (.inr k))
    {w : V (I⊕J)} (law : capacities w) (big : (∑ j,w (.inr j))≤∑ i,w (.inl i))
    (heavyL : ∀ i,(8/15)*(1-w (.inl i))<∑ j,w (.inr j))
    (heavyR : ∀ j,(8/15)*(1-w (.inr j))<∑ i,w (.inl i)) : goodHands A w := by
  classical
  have total : (∑ i,w (.inl i))+(∑ j,w (.inr j))=1 := by rw [←Fintype.sum_sum_type];exact law.2
  have bound z : w z≤1 := (single_le_sum (f:=w) (fun i _=>law.1 i) (mem_univ z)).trans_eq law.2
  haveI : Nonempty I := by
    by_contra miss
    letI : IsEmpty I := not_nonempty_iff.mp miss
    simp at total big
    linarith
  haveI : Nonempty J := by
    by_contra miss
    letI : IsEmpty J := not_nonempty_iff.mp miss
    have q := heavyL (Classical.arbitrary I);simp at q
    linarith only [q,bound (.inl (Classical.arbitrary I))]
  rcases subsingleton_or_nontrivial I with u|u
  · exact single_shore_half table model right law
  rcases subsingleton_or_nontrivial J with v|v
  · let e := Equiv.sumComm J I
    apply goodHands_reindex e
    exact single_shore_half table (model.pull e e.injective) left (pull_capacities e law)
  exact big_shores_half table model left right law big heavyL heavyR

theorem either_shores_half (table : CubicPanelCensus)
    {A : M ((I⊕J)×Fin 10)} {E : (I⊕J)→(I⊕J)→Prop} (model : Completed A E)
    (left : ∀ i k : I,¬E (.inl i) (.inl k)) (right : ∀ j k : J,¬E (.inr j) (.inr k))
    {w : V (I⊕J)} (law : capacities w)
    (heavyL : ∀ i,(8/15)*(1-w (.inl i))<∑ j,w (.inr j))
    (heavyR : ∀ j,(8/15)*(1-w (.inr j))<∑ i,w (.inl i)) : goodHands A w := by
  rcases le_total (∑ j,w (.inr j)) (∑ i,w (.inl i)) with big|big
  · exact ordered_shores_half table model left right law big heavyL heavyR
  · let e := Equiv.sumComm J I
    apply goodHands_reindex e
    exact ordered_shores_half table (model.pull e e.injective) right left (pull_capacities e law) big heavyR heavyL
end
end SparseHalfSuite.PetersenPieces
#print axioms SparseHalfSuite.PetersenPieces.pull_capacities
#print axioms SparseHalfSuite.PetersenPieces.single_shore_half
#print axioms SparseHalfSuite.PetersenPieces.ordered_shores_half
#print axioms SparseHalfSuite.PetersenPieces.either_shores_half
