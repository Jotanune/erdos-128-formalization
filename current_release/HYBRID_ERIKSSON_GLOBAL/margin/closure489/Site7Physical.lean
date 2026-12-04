import AnchorMarkedDegree
import ParametricSignature

open Finset R3Spectral SparseHalfSuite
open SparseHalfSuite.Cuts SparseHalfSuite.Completion SparseHalfSuite.Minimum
open SparseHalfSuite.PathStructure SparseHalfSuite.DegreeReduction

namespace Site7Physical
noncomputable section
variable {Vtx : Type} [Fintype Vtx] [DecidableEq Vtx]
    {E : Vtx → Vtx → Prop} [DecidableRel E] {w : V Vtx}

theorem finite_mark (sy : Symmetric E) (ir : Irreflexive E) (tf : TriangleFree E)
    (hw : capacities w) {b cap : ℝ} (bad : b ≤ beta (matrixOf E) w)
    (left : 1/3 ≤ cap) (right : cap ≤ 3/8) (small : lowerEnvelope cap < b)
    (large : 3/128 < b) (mark : (Fin 6 → Vtx) → ℝ) (hm : ∀ r, 0 ≤ mark r) :
    0 ≤ ∑ r : Fin 6 → Vtx, (∏ j, w (r j))*mark r *
      (∑ v, w v*(cap - matrixOf E (r 0) v)) := by
  apply AnchorMarkedDegree.conditional_degree_price w _ mark (fun r => r 0) (matrixOf E) cap
  · exact hw.2
  · intro r
    exact Finset.prod_nonneg (fun j _ => hw.1 (r j))
  · exact hm
  · intro u
    let N := univ.filter (E u)
    have ind : Independent E N := by
      intro i hi j hj edge
      exact tf u i j (mem_filter.mp hi).2 edge (sy (mem_filter.mp hj).2)
    have bound := independent_cap_parametric sy ir tf hw bad left right small large N ind
    have mass : (∑ v, w v*matrixOf E u v) = value w N := by
      simp only [matrixOf, N, value, Finset.sum_filter, mul_ite, mul_one, mul_zero]
    exact mass.trans_le bound.le

theorem legal477 : lowerEnvelope (185911/500000) < 477/20000 ∧
    1/3 ≤ (185911/500000 : ℝ) ∧ (185911/500000 : ℝ) ≤ 3/8 ∧ (3/128 : ℝ) < 477/20000 := by
  norm_num [lowerEnvelope]
theorem legal191 : lowerEnvelope (92909/250000) < 191/8000 ∧
    1/3 ≤ (92909/250000 : ℝ) ∧ (92909/250000 : ℝ) ≤ 3/8 ∧ (3/128 : ℝ) < 191/8000 := by
  norm_num [lowerEnvelope]
end
end Site7Physical
#print axioms Site7Physical.finite_mark
