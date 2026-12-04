import BandEndpoint
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

namespace HybridEriksson.Marked
open scoped BigOperators

/-- The probability of a disjoint test factors under a fixed product law. -/
theorem disjoint {I J : Type*} [Fintype I] [Fintype J] (p f : I → ℝ) (q g : J → ℝ) :
    (∑ i, ∑ j, (p i * q j) * (f i * g j)) =
      (∑ i, p i * f i) * (∑ j, q j * g j) := by
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- Every common extension dominates the color-fiber lower envelope pointwise in expectation. -/
theorem fiber_bound {U C S : Type*} [Fintype U] [Fintype C] [Fintype S]
    (weights : U → C → ℝ) (project : U → C → S → ℝ) (f : S → ℝ) (m : U → ℝ)
    (hw : ∀ u c, 0 ≤ weights u c)
    (hm : ∀ u c, m u ≤ ∑ s, project u c s * f s) :
    (∑ u, (∑ c, weights u c) * m u) ≤
      ∑ s, (∑ u, ∑ c, weights u c * project u c s) * f s := by
  calc
    _ = ∑ u, ∑ c, weights u c * m u := by simp_rw [Finset.sum_mul]
    _ ≤ ∑ u, ∑ c, weights u c * ∑ s, project u c s * f s :=
      Finset.sum_le_sum (fun u _ => Finset.sum_le_sum
        (fun c _ => mul_le_mul_of_nonneg_left (hm u c) (hw u c)))
    _ = ∑ u, ∑ c, ∑ s, (weights u c * project u c s) * f s := by
      simp_rw [Finset.mul_sum, mul_assoc]
    _ = _ := by
      simp_rw [Finset.sum_mul]
      calc
        _ = ∑ u, ∑ s, ∑ c, weights u c * project u c s * f s := by
          apply Finset.sum_congr rfl
          intro u _
          rw [Finset.sum_comm]
        _ = _ := Finset.sum_comm

end HybridEriksson.Marked
#print axioms HybridEriksson.Marked.fiber_bound
#print axioms HybridEriksson.Marked.disjoint
#check SparseHalfSuite.Cuts.Archive.Historical.Hybrid.universal_endpoint
