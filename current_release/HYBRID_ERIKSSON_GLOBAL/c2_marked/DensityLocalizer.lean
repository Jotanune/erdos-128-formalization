import RootedIID

namespace HybridFiniteLift
open scoped BigOperators

theorem expectation_mul_independent {I J V : Type*}
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype V]
    (w : V → ℝ) (f : (I → V) → ℝ) (g : (J → V) → ℝ) :
    expectation (I ⊕ J) w (fun z =>
      f (fun i => z (Sum.inl i)) * g (fun j => z (Sum.inr j))) =
      expectation I w f * expectation J w g := by
  rw [expectation_split]
  simp only [Sum.elim_inl, Sum.elim_inr, expectation_const_mul]
  unfold expectation
  simp only [Finset.sum_mul, mul_assoc]

theorem localized_root_square {I R U V : Type*}
    [Fintype I] [DecidableEq I] [Fintype R] [DecidableEq R]
    [Fintype U] [DecidableEq U] [Fintype V] (w : V → ℝ) (hw : ∀ v, 0 ≤ w v)
    (marker : (I → V) → ℝ) (hm : 0 ≤ expectation I w marker)
    (price : (R → V) → ℝ) (hp : ∀ r, 0 ≤ price r)
    (flag : (R → V) → (U → V) → ℝ) :
    0 ≤ expectation (I ⊕ (R ⊕ (U ⊕ U))) w (fun z =>
      marker (fun i => z (Sum.inl i)) * rootedProduct price flag (fun j => z (Sum.inr j))) := by
  rw [expectation_mul_independent]
  exact mul_nonneg hm (rooted_gram_nonneg w hw price hp flag)

theorem density_interval_marker {I J V : Type*}
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype V]
    (w : V → ℝ) (a : (I → V) → ℝ) (b : (J → V) → ℝ)
    (lo hi rho : ℝ) (hlo : lo ≤ rho) (hhi : rho ≤ hi)
    (ha : expectation I w a = rho - lo) (hb : expectation J w b = hi - rho) :
    0 ≤ expectation (I ⊕ J) w (fun z => a (fun i => z (Sum.inl i)) *
                                            b (fun j => z (Sum.inr j))) := by
  rw [expectation_mul_independent, ha, hb]
  exact mul_nonneg (sub_nonneg.mpr hlo) (sub_nonneg.mpr hhi)

end HybridFiniteLift
#print axioms HybridFiniteLift.expectation_mul_independent
#print axioms HybridFiniteLift.localized_root_square
#print axioms HybridFiniteLift.density_interval_marker
