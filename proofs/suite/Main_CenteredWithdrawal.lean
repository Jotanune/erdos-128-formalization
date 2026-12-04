import Main_CubicUniversal
import Rigidity_WeightedMantel
open Finset R3Spectral
namespace SparseHalfSuite.CubicLaw
open Cuts
noncomputable section
variable {I : Type} [Fintype I]

/-- Comparison on one and the same capacity and quota. Mantel suffices for
the exact sign even when the occupied subgraph is a balanced bipartite graph. -/
theorem withdrawal_difference {m t e : ℝ} (pos : 0<m) (mantel : 4*e≤m^2) :
    let D:=t^3/(3*m)
    let R:=((2*t-m)/m)*e+(m-t)^3/(3*m)
    D-R=((2*t-m)/m)*((m-2*t)^2/12+m^2/4-e) ∧ (R<D ↔ m<2*t) := by
  intro D R
  have id : D-R=((2*t-m)/m)*((m-2*t)^2/12+m^2/4-e) := by dsimp [D,R];field_simp;ring
  refine ⟨id,?_⟩
  have non : 0≤(m-2*t)^2/12+m^2/4-e := by linarith only [sq_nonneg (m-2*t),mantel]
  constructor
  · intro better
    by_contra! h
    have neg:=mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg (show 2*t-m≤0 by linarith only [h]) pos.le) non
    linarith only [id,neg,better]
  · intro h
    have strict : 0<(m-2*t)^2/12+m^2/4-e := by
      linarith only [sq_pos_of_ne_zero (sub_ne_zero.mpr h.ne),mantel]
    linarith only [id,mul_pos (div_pos (by linarith only [h] : 0<2*t-m) pos) strict]

theorem centered_withdrawal (A : M I) (tf : R4Sphere.TF A) (a : V I) (law : capacities a)
    (bisection : DiscreteParts 2 (1/16)) (trisection : DiscreteParts 3 (1/36))
    {t : ℝ} (lo : 0≤t) (hi : t≤1) :
    QuotaBound A a t (min (t^3/3) ((2*t-1)*energy A a+(1-t)^3/3)) ∧
      (((2*t-1)*energy A a+(1-t)^3/3)<t^3/3 ↔ 1<2*t) := by
  have cubic (q : ℝ) (qp : 0≤q) (qh : q≤1) : QuotaBound A a q (q^3/3) := by
    apply quota_mono (centered_cubic A tf bisection trisection a law q qp qh)
    linarith only [pow_nonneg qp 3]
  have first:=cubic t lo hi
  have other:=complement_quota tf.symmetry law (cubic (1-t) (sub_nonneg.mpr hi) (by linarith only [lo]))
  rw [show 1-(1-t)=t by ring,show 1-2*(1-t)=2*t-1 by ring] at other
  have mantel:=Deletion.mantel_weighted A tf a law.1
  rw [law.2] at mantel
  refine ⟨?_,?_⟩
  · rcases le_total (t^3/3) ((2*t-1)*energy A a+(1-t)^3/3) with h|h
    · rwa [min_eq_left h]
    · rwa [min_eq_right h]
  · simpa only [mul_one,div_one] using (withdrawal_difference (t:=t) zero_lt_one mantel).2
end
end SparseHalfSuite.CubicLaw
#print axioms SparseHalfSuite.CubicLaw.withdrawal_difference
#print axioms SparseHalfSuite.CubicLaw.centered_withdrawal
