import Rigidity_ChvatalSquare
import Rigidity_ChvatalSymmetry
import Rigidity_ChvatalHand
open Finset R3Spectral
namespace SparseHalfSuite.ChvatalModel
noncomputable section

theorem transport {s t u v : ℝ} (k : Fin 3) (eq : laws s t∘reorder k=laws u v)
    (hw : capacities (laws s t)) : capacities (laws u v) ∧ beta A (laws s t)=beta A (laws u v) := by
  have cap : capacities (laws s t ∘reorder k) := ⟨fun i=>hw.1 _,((symmetry k).sum_comp (laws s t)).trans hw.2⟩
  exact ⟨eq ▸ cap,(symmetry_cost k _ hw).symm.trans (congrArg (beta A) eq)⟩

theorem weighted_chvatal (w : V (Fin 12)) (hw : capacities w) (low : ∀ i,1/3≤row A w i) :
    beta A w≤1/64 := by
  obtain ⟨eq,hs,ht⟩:=capacity_square w hw low
  have law : capacities (laws (w 10) (w 11)) := eq ▸ hw
  have ordered (s t : ℝ) (s0 : 0≤s) (t0 : 0≤t) (sc : s≤1/12) (tc : t≤1/12)
      (cap : capacities (laws s t)) : beta A (laws s t)≤1/64 := by
    rcases le_total t s with h|h
    · exact fundamental_triangle t0 h sc cap
    · obtain ⟨new,price⟩:=transport 2 (transform_2 s t) cap
      exact price.trans_le (fundamental_triangle s0 h tc new)
  have foldT (s t : ℝ) (s0 : 0≤s) (sc : s≤1/12) (tb : t∈Set.Icc 0 (1/6))
      (cap : capacities (laws s t)) : beta A (laws s t)≤1/64 := by
    by_cases tc : t≤1/12
    · exact ordered s t s0 tb.1 sc tc cap
    · obtain ⟨new,price⟩:=transport 1 (transform_1 s t) cap
      exact price.trans_le (ordered s (1/6-t) s0 (sub_nonneg.mpr tb.2) sc (by linarith) new)
  apply (congrArg (beta A) eq).trans_le
  by_cases sc : w 10≤1/12
  · exact foldT _ _ hs.1 sc ht law
  · obtain ⟨new,price⟩:=transport 0 (transform_0 (w 10) (w 11)) law
    exact price.trans_le (foldT _ _ (sub_nonneg.mpr hs.2) (by linarith) ht new)
end
end SparseHalfSuite.ChvatalModel
#print axioms SparseHalfSuite.ChvatalModel.transport
#print axioms SparseHalfSuite.ChvatalModel.weighted_chvatal
