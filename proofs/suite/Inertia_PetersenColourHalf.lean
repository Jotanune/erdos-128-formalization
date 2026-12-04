import Inertia_PetersenShoreCases
open Finset R3Spectral
namespace SparseHalfSuite.PetersenPieces
open TraceCut Minimum PathStructure DegreeReduction FiniteRows
noncomputable section
variable {I J : Type} [Fintype I] [Fintype J] {E : I→I→Prop} [DecidableRel E]

theorem total_row (e : J≃I) (p : V I) (v : I) :
    value p (traceRow E univ v)=∑ j,if E v (e j) then p (e j) else 0 := by
  unfold value traceRow;rw [sum_filter];exact (e.sum_comp (fun j=>if E v j then p j else 0)).symm

theorem colour_half (table : CubicPanelCensus) {A : M (I×Fin 10)} (model : Completed A E)
    {p : V I} (hp : capacities p) (c : I→Bool) (proper : ∀ i j,E i j→c i≠c j)
    (heavy : ∀ i,(8/15)*(1-p i)<value p (traceRow E univ i)) : goodHands A p := by
  classical
  let L := {i : I // c i=true}
  let R := {j : I // ¬c j=true}
  let e : (L⊕R)≃I := Equiv.sumCompl (fun i=>c i=true)
  have noL (i k : L) : ¬E (e (.inl i)) (e (.inl k)) :=
    fun edge=>proper _ _ edge (i.property.trans k.property.symm)
  have noR (j k : R) : ¬E (e (.inr j)) (e (.inr k)) := by
    have j0 : c j.val=false := Bool.eq_false_iff.mpr j.property
    have k0 : c k.val=false := Bool.eq_false_iff.mpr k.property
    exact fun edge=>proper _ _ edge (j0.trans k0.symm)
  have guardL (i : L) : (8/15)*(1-p (e (.inl i)))<∑ j : R,p (e (.inr j)) := by
    have h := heavy (e (.inl i));rw [total_row e,Fintype.sum_sum_type] at h
    simpa only [if_neg (noL i _),sum_const_zero,zero_add] using h.trans_le
      (add_le_add_left (sum_le_sum (s:=univ) (fun j _=>show (if E (e (.inl i)) (e (.inr j)) then p (e (.inr j)) else 0)≤p (e (.inr j)) by split_ifs <;> first | exact le_rfl | exact hp.1 _)) _)
  have guardR (j : R) : (8/15)*(1-p (e (.inr j)))<∑ i : L,p (e (.inl i)) := by
    have h := heavy (e (.inr j));rw [total_row e,Fintype.sum_sum_type] at h
    simpa only [if_neg (noR j _),sum_const_zero,add_zero] using h.trans_le
      (add_le_add_right (sum_le_sum (s:=univ) (fun i _=>show (if E (e (.inr j)) (e (.inl i)) then p (e (.inl i)) else 0)≤p (e (.inl i)) by split_ifs <;> first | exact le_rfl | exact hp.1 _)) _)
  exact goodHands_reindex e (either_shores_half table (model.pull e e.injective) noL noR (pull_capacities e hp) guardL guardR)
end
end SparseHalfSuite.PetersenPieces
#print axioms SparseHalfSuite.PetersenPieces.total_row
#print axioms SparseHalfSuite.PetersenPieces.colour_half
