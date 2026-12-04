import MixedFour
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
open scoped BigOperators
namespace HybridFiniteLift
noncomputable section
/-- The nonnegative budgets may be distinct positive combinations of physical rows.
    Each marker only has to have nonnegative mean on the same underlying weighted graph. -/
theorem incompatible_four_programs {V : Type*} [Fintype V] (w : V → ℝ)
    (hw : ∑ v,w v = 1) (f g h : (Fin 4 → V) → ℝ)
    (hg : 0 ≤ expectation (Fin 4) w g) (hh : 0 ≤ expectation (Fin 4) w h)
    (t a b p q : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (highCost : p + a * expectation (Fin 4 ⊕ Fin 4) w (fun z =>
      (f (fun i => z (Sum.inl i))-t)*g (fun i => z (Sum.inr i))) < 0)
    (lowCost : q + b * expectation (Fin 4 ⊕ Fin 4) w (fun z =>
      (t-f (fun i => z (Sum.inl i)))*h (fun i => z (Sum.inr i))) < 0) : False := by
  rcases le_total t (expectation (Fin 4) w f) with hs | hs
  · have hm : 0 ≤ expectation (Fin 4) w (fun x => f x-t) := by
      simp only [expectation,mul_sub,Finset.sum_sub_distrib,←Finset.sum_mul,sampleWeight_sum w hw,one_mul] at *
      exact sub_nonneg.mpr hs
    have H := mixed_four_nonneg w (fun x => f x-t) g hm hg
    exact (not_lt_of_ge (add_nonneg hp (mul_nonneg ha H))) highCost
  · have hm : 0 ≤ expectation (Fin 4) w (fun x => t-f x) := by
      simp only [expectation,mul_sub,Finset.sum_sub_distrib,←Finset.sum_mul,sampleWeight_sum w hw,one_mul] at *
      exact sub_nonneg.mpr hs
    have H := mixed_four_nonneg w (fun x => t-f x) h hm hh
    exact (not_lt_of_ge (add_nonneg hq (mul_nonneg hb H))) lowCost
end
end HybridFiniteLift
#print axioms HybridFiniteLift.incompatible_four_programs
