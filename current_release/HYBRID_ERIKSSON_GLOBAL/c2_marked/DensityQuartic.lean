import DensityLocalizer
import Mathlib.Tactic.Ring
namespace HybridFiniteLift
noncomputable section
/-- Each multiplication draws fresh positions, so physical vertices may coincide. -/
def independentPair {I J V : Type*} (f : (I → V) → ℝ) (g : (J → V) → ℝ) (z : I ⊕ J → V) : ℝ :=
  f (fun i => z (Sum.inl i)) * g (fun j => z (Sum.inr j))
theorem expectation_pair {I J V : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype V]
    (w : V → ℝ) (f : (I → V) → ℝ) (g : (J → V) → ℝ) :
    expectation (I ⊕ J) w (independentPair f g) = expectation I w f * expectation J w g :=
  expectation_mul_independent w f g
theorem edge_powers_four {V : Type*} [Fintype V] (w : V → ℝ) (e : (Fin 2 → V) → ℝ) :
    let ρ := expectation (Fin 2) w e
    let e₂ := independentPair e e
    let e₃ := independentPair e₂ e
    let e₄ := independentPair e₂ e₂
    expectation _ w e₂ = ρ^2 ∧ expectation _ w e₃ = ρ^3 ∧ expectation _ w e₄ = ρ^4 := by
  dsimp only
  constructor
  · rw [expectation_pair]; ring
  constructor
  · simp only [expectation_pair]; ring
  · simp only [expectation_pair]; ring

theorem scaled_density_quartic (l h ρ a b c u v : ℝ) (hl : l ≤ ρ) (hh : ρ ≤ h)
    (strict : l < h) :
    let z := (ρ-l)/(h-l)
    0 ≤ (a+b*z+c*z^2)^2 ∧ 0 ≤ z*(1-z)*(u+v*z)^2 := by
  dsimp only
  have den := sub_pos.mpr strict
  have pos := div_nonneg (sub_nonneg.mpr hl) den.le
  have cap : (ρ-l)/(h-l) ≤ 1 := (div_le_one den).mpr (sub_le_sub_right hh _)
  exact ⟨sq_nonneg _,mul_nonneg (mul_nonneg pos (sub_nonneg.mpr cap)) (sq_nonneg _)⟩
end
end HybridFiniteLift
#print axioms HybridFiniteLift.edge_powers_four
#print axioms HybridFiniteLift.scaled_density_quartic
