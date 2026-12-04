import Main_SitePurchases

namespace AnchorMarkedDegree
open scoped BigOperators
variable {V R : Type*} [Fintype V] [Fintype R]

/-- Each r may encode six sampled vertices, all incidences inside them,
and a possibly repeated marked site. Only the extension vertex is fresh. -/
theorem conditional_degree_price (w : V → ℝ) (mass flag : R → ℝ)
    (root : R → V) (E : V → V → ℝ) (cap : ℝ)
    (unit : ∑ v, w v = 1) (hm : ∀ r, 0 ≤ mass r) (hf : ∀ r, 0 ≤ flag r)
    (hd : ∀ u, (∑ v, w v*E u v) ≤ cap) :
    0 ≤ ∑ r, mass r*flag r * (∑ v, w v*(cap-E (root r) v)) := by
  apply Finset.sum_nonneg
  intro r _
  apply mul_nonneg (mul_nonneg (hm r) (hf r))
  simp_rw [mul_sub]
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, unit, one_mul]
  exact sub_nonneg.mpr (hd (root r))

end AnchorMarkedDegree
#print axioms AnchorMarkedDegree.conditional_degree_price
