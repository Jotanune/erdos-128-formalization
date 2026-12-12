import Colours.Intensity

namespace L128.Tariff
open Erdos128 Finset Colours
open scoped Classical
noncomputable section
set_option warningAsError true
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
universe u

structure Rate where
  a : ℚ
  k : ℚ
  L : ℚ
  c : ℚ
  deriving DecidableEq, Repr

/-- Occupations encoded by a signed subweight p with -w ≤ p ≤ w. -/
def Valid (r : Rate) : Prop :=
  ∀ {V : Type u} [Fintype V] {G : SimpleGraph V} {w : V → ℝ} {A : V → V → ℝ},
    Scene G w A → High A w (1/50) → rho A w ≤ 7751/40000 →
    ∀ p : V → ℝ, (∀ i, -w i ≤ p i ∧ p i ≤ w i) →
    0 ≤ (rho A w + J A p p)/4 + (r.L:ℝ)*J A p w - (r.k:ℝ)*mass p
       + (r.a:ℝ)*(mass p)^2 - (r.c:ℝ)

end
end L128.Tariff

