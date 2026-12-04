import Main_VegaDegree

open Finset R3Spectral
namespace SparseHalfSuite.VegaDegree

/-- Cut a simplex or a finite convex hull whose only negative generator has
height -s. The retained generators and its zero-height contacts suffice,
including boundary weights and generators of height zero. -/
theorem one_negative_clip {I J : Type} [Fintype J] (points : J → I → ℝ)
    (bad : I → ℝ) (height weight : J → ℝ) {s b : ℝ}
    (sp : 0 < s) (bn : 0 ≤ b) (hn : ∀ j, 0 ≤ height j) (wn : ∀ j, 0 ≤ weight j)
    (prob : (∑ j, weight j) + b = 1) (feasible : b*s ≤ ∑ j, weight j*height j) :
    ∃ u v : J → ℝ, (∀ j : J, 0 ≤ u j ∧ 0 ≤ v j) ∧ (∑ j : J, (u j + v j)) = 1 ∧
      ∀ i, b*bad i + (∑ j, weight j*points j i) =
        ∑ j, (u j*points j i + v j*((s*points j i+height j*bad i)/(s+height j))) := by
  classical
  let d := ∑ j, weight j*height j
  have dn : 0 ≤ d := sum_nonneg (fun j _ => mul_nonneg (wn j) (hn j))
  let z := b/d
  have zn : 0 ≤ z := div_nonneg bn dn
  have budget : z*s ≤ 1 := by
    rcases dn.eq_or_lt with h | h
    · simp [z, ← h]
    · change (b/d)*s ≤ 1
      rw [div_mul_eq_mul_div, div_le_iff₀ h, one_mul]
      exact feasible
  have pays : z*d = b := by
    rcases dn.eq_or_lt with h | h
    · have hzero : b=0 := by
        have hbs : b*s ≤ 0 := feasible.trans_eq h.symm
        apply le_antisymm _ bn
        by_contra! h
        exact (mul_pos h sp).not_ge hbs
      simp [z,hzero]
    · exact div_mul_cancel₀ _ h.ne'
  let u j := weight j*(1-z*s)
  let v j := weight j*z*(s+height j)
  have both j : u j + v j = weight j + z*(weight j*height j) := by
    dsimp [u,v]
    ring
  refine ⟨u,v,fun j => ⟨mul_nonneg (wn j) (sub_nonneg.mpr budget),
    mul_nonneg (mul_nonneg (wn j) zn) (add_nonneg sp.le (hn j))⟩, ?_, ?_⟩
  · simp_rw [both, sum_add_distrib, ← mul_sum]
    change (∑ j, weight j) + z*d = 1
    rwa [pays]
  · intro i
    have bill j : u j*points j i + v j*((s*points j i+height j*bad i)/(s+height j)) =
        weight j*points j i + (z*(weight j*height j))*bad i := by
      have positive := add_pos_of_pos_of_nonneg sp (hn j)
      dsimp [u,v]
      field_simp [positive.ne']
      ring
    simp_rw [bill, sum_add_distrib, ← sum_mul, ← mul_sum]
    change b*bad i + _ = _ + (z*d)*bad i
    rw [pays,add_comm]

end SparseHalfSuite.VegaDegree
#print axioms SparseHalfSuite.VegaDegree.one_negative_clip
