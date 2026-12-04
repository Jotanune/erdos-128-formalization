import Main_DensityMatching

open Finset
namespace SparseHalfSuite.CubicLaw

/-- Count relabellings of a fixed-point-free partner permutation sending a
specified label to one specified distinct partner. -/
theorem uniform_partner_count {S : Type} [Fintype S] [DecidableEq S]
    (τ : Equiv.Perm S) (free : ∀ a, τ a ≠ a) (i j : S) (ij : i ≠ j) :
    (Fintype.card S - 1) * Fintype.card {σ : Equiv.Perm S // relabelPartner τ σ i = j} =
      Fintype.card (Equiv.Perm S) := by
  classical
  let proj (σ : Equiv.Perm S) := relabelPartner τ σ i
  let d (u : S) := Fintype.card {σ : Equiv.Perm S // proj σ = u}
  have total : Fintype.card (Equiv.Perm S) = ∑ u, d u := by
    rw [← Fintype.card_sigma]
    exact Fintype.card_congr (Equiv.sigmaFiberEquiv proj).symm
  have zero : d i = 0 := Fintype.card_eq_zero_iff.mpr ⟨fun s => relabelPartner_ne τ s.1 free i s.2⟩
  have other : (∑ u ∈ Finset.univ.erase i, d u) =
      ∑ _u ∈ Finset.univ.erase i, d j := by
    apply Finset.sum_congr rfl
    intro u hu
    exact equal_partner_fibres τ i u j (Finset.ne_of_mem_erase hu).symm ij
  rw [total, ← Finset.add_sum_erase Finset.univ d (Finset.mem_univ i), zero, zero_add, other]
  simp [d, proj, Finset.card_erase_of_mem]


/-- Uniform merging preserves the improved density budget even if the estimates
for the within-piece energy and the residual energy are both tight. -/
theorem merge_cost_bound {m t c w j : ℝ} (hm : 2 ≤ m) (hc : c ≤ 1 / 2)
    (hw : w ≤ c * (t / 2)^2) (hj : j ≤ m * t^2 / 2) :
    w + (j-w)/(2*m-1) ≤ (1/3 + c/6)*t^2 := by
  have den : 0 < 2*m-1 := by linarith
  calc
    w + (j-w)/(2*m-1) = ((2*m-2)*w+j)/(2*m-1) := by
      field_simp [ne_of_gt den]
      ring
    _ ≤ ((2*m-2)*(c*(t/2)^2)+m*t^2/2)/(2*m-1) :=
      (div_le_div_iff_of_pos_right den).mpr
        (add_le_add (mul_le_mul_of_nonneg_left hw (by linarith)) hj)
    _ ≤ (1/3+c/6)*t^2 := by
      apply (div_le_iff₀ den).mpr
      nlinarith only [mul_nonneg (mul_nonneg (sub_nonneg.mpr hm) (by linarith : 0 ≤ 1-c)) (sq_nonneg t)]

end SparseHalfSuite.CubicLaw
#print axioms SparseHalfSuite.CubicLaw.uniform_partner_count
#print axioms SparseHalfSuite.CubicLaw.merge_cost_bound
