import DensityLocalizer
open scoped BigOperators
namespace HybridFiniteLift
/-- Each factor uses four fresh draws from the same weighted graph. Its mean can have a separate proof. -/
theorem mixed_four_nonneg {V : Type*} [Fintype V] (w : V → ℝ)
    (f g : (Fin 4 → V) → ℝ) (hf : 0 ≤ expectation (Fin 4) w f)
    (hg : 0 ≤ expectation (Fin 4) w g) :
    0 ≤ expectation (Fin 4 ⊕ Fin 4) w
      (fun z => f (fun i => z (Sum.inl i)) * g (fun j => z (Sum.inr j))) := by
  rw [expectation_mul_independent]
  exact mul_nonneg hf hg
end HybridFiniteLift
#print axioms HybridFiniteLift.mixed_four_nonneg
