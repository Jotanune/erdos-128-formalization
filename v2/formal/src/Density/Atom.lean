import Density.PairMean
import Tariff.Spec

/-! The quadratic majorant holds in conditional mean. The term multiplied by the positive part of the tariff is a square after averaging. -/
namespace L128.Density
open Erdos128 Finset L128.Colours L128.Flags
open scoped Classical
noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V}
  {A : V → V → ℝ} {w f g P U : V → ℝ}

variable {Ω : Type*} [Fintype Ω] {p : Ω → ℝ} {B : Ω → V → V → Bool}
open L128.Tariff
variable {r : Rate}

def atom (r : Rate) (e x y : ℝ) : ℝ :=
  (4:ℝ)⁻¹*(e+x*y*e) + (r.L:ℝ)/2*(x*e+y*e) - (r.k:ℝ)/2*(x+y)
  + (r.a:ℝ)*(x*y) - (r.c:ℝ)

def slope (r : Rate) (e x y u v : ℝ) : ℝ :=
  (e/4+(r.a:ℝ))*(u*y+x*v) + ((r.L:ℝ)*e-(r.k:ℝ))/2*(u+v)

def curve (r : Rate) (e u v : ℝ) : ℝ :=
  (4:ℝ)⁻¹*(u*v*e) + (r.a:ℝ)*(u*v)

def major (r : Rate) (e u v : ℝ) : ℝ :=
  (4:ℝ)⁻¹*(max (u*v) 0*e) + max (r.a:ℝ) 0*(u*v)

theorem atom_step (r : Rate) (e x y u v t : ℝ) :
    atom r e (x+t*u) (y+t*v)=atom r e x y+t*slope r e x y u v+t^2*curve r e u v := by
  unfold atom slope curve
  ring

theorem atom_mean (h : Stage G w A p B) (r : Rate) (M : Mark V Ω) (X : ℕ → ℝ) :
    lawMean (twice w p) (fun z=>atom r (one (edge B M z)) (X (M.tag z.1)) (X (M.tag z.2)))=
      (rho A w + J A (tilt w p M X) (tilt w p M X))/4 + (r.L:ℝ)*J A (tilt w p M X) w
      - (r.k:ℝ)*mass (tilt w p M X) + (r.a:ℝ)*(mass (tilt w p M X))^2 - (r.c:ℝ) := by
  simp only [atom,lawMean_add,lawMean_sub,lawMean_smul,lawMean_const h.twin,
    joint_edge h.coin,coin_mean h.coin,coin_fst h.coin,coin_snd h.coin,
    plain_fst h.hw h.coin.law,plain_snd h.hw h.coin.law,no_edge]
  rw [J_sym h.toScene w]
  ring

theorem atom_valid (h : Stage G w A p B) (hr : Valid.{u} r) (M : Mark V Ω)
    {X : ℕ → ℝ} (hx : ∀ i, -1 ≤ X i ∧ X i≤1) :
    0 ≤ lawMean (twice w p)
      (fun z=>atom r (one (edge B M z)) (X (M.tag z.1)) (X (M.tag z.2))) := by
  rw [atom_mean h]
  exact hr h.toScene h.large h.low _ (tilt_range h.hw h.coin.law M hx)

theorem major_bounds (h : Stage G w A p B) (r : Rate) (M : Mark V Ω) (Y : ℕ → ℝ) :
    max (lawMean (twice w p)
      (fun z=>curve r (one (edge B M z)) (Y (M.tag z.1)) (Y (M.tag z.2)))) 0 ≤
    lawMean (twice w p)
      (fun z=>major r (one (edge B M z)) (Y (M.tag z.1)) (Y (M.tag z.2))) := by
  have he (z : Twin V Ω) : 0 ≤ one (edge B M z) := by unfold one; split <;> norm_num
  have hc : 0 ≤ mass (tilt w p M Y)*mass (tilt w p M Y) := mul_self_nonneg _
  simp only [curve,major,lawMean_add,lawMean_smul,no_edge]
  apply max_le
  · apply add_le_add
    · refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      exact sum_le_sum fun z _=>mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (he z)) (h.twin.1 z)
    · exact mul_le_mul_of_nonneg_right (le_max_left _ _) hc
  · apply add_nonneg
    · refine mul_nonneg (by norm_num) (mean_nonnegative h.twin ?_)
      exact fun z=>mul_nonneg (le_max_right _ _) (he z)
    · exact mul_nonneg (le_max_right _ _) hc

end
end L128.Density
#print axioms L128.Density.atom_step
#print axioms L128.Density.atom_valid
#print axioms L128.Density.major_bounds
