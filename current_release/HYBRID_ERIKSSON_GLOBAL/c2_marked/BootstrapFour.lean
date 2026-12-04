import DensityLocalizer
import Mathlib.Tactic.Linarith
open scoped BigOperators
open Finset
namespace HybridFiniteLift
noncomputable section
/-- Two separately verified linear certificates bound a single four-site statistic. -/
theorem four_site_interval {V : Type*} [Fintype V] (w : V → ℝ) (hw : ∑ v,w v = 1)
    (f : (Fin 4 → V) → ℝ) (L U lowerBudget upperBudget : ℝ)
    (hs : 0 ≤ lowerBudget) (ht : 0 ≤ upperBudget)
    (low : -expectation (Fin 4) w f + lowerBudget < -L)
    (high : expectation (Fin 4) w f + upperBudget < U) :
    0 ≤ expectation (Fin 4 ⊕ Fin 4) w (fun z =>
      (f (fun i=>z (Sum.inl i))-L)*(U-f (fun i=>z (Sum.inr i)))) := by
  apply density_interval_marker w (fun x : Fin 4 → V => f x-L) (fun x : Fin 4 → V => U-f x)
    L U (expectation (Fin 4) w f) (by linarith only [hs,low]) (by linarith only [ht,high])
  · simp only [expectation,mul_sub,sum_sub_distrib,←sum_mul,sampleWeight_sum w hw,one_mul]
  · simp only [expectation,mul_sub,sum_sub_distrib,←sum_mul,sampleWeight_sum w hw,one_mul]
end
end HybridFiniteLift
#print axioms HybridFiniteLift.four_site_interval
