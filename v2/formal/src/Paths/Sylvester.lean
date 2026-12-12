import Paths.Wide
import Paths.Short
import Paths.High

namespace L128.Paths.Plan
open Digits Digits.Expr
noncomputable section
set_option warningAsError true
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192
variable {ι : Type*} [Fintype ι] (K : Kernel ι)


structure Positive (x y z a b c : ℝ) : Prop where
  one : 0 < x
  two : 0 < x*a-y^2/4
  three : 0 < x*a*c+(y*b*z-x*b^2-a*z^2-c*y^2)/4

theorem form_property {x y z a b c : ℝ} (h : Positive x y z a b c) (u v w : ℝ) :
    0 ≤ Kernel.Q₃ x y z a b c u v w ∧
    (Kernel.Q₃ x y z a b c u v w=0 → u=0 ∧ v=0 ∧ w=0) := by
  let m := x*a-y^2/4
  let d := x*a*c+(y*b*z-x*b^2-a*z^2-c*y^2)/4
  have hx := h.one
  have hm : 0<m := h.two
  have hd : 0<d := h.three
  let s := x*u+y*v/2+z*w/2
  let t := m*v+(x*b/2-y*z/4)*w
  have eq : x*m*Kernel.Q₃ x y z a b c u v w =
       m*s^2+t^2+x*d*w^2 := by
    unfold Kernel.Q₃ s t d m
    ring
  have h₁ := mul_nonneg hm.le (sq_nonneg s)
  have h₂ := sq_nonneg t
  have h₃ := mul_nonneg (mul_pos hx hd).le (sq_nonneg w)
  constructor
  · exact nonneg_of_mul_nonneg_right (eq.symm ▸ add_nonneg (add_nonneg h₁ h₂) h₃ :
        0 ≤ x*m*Kernel.Q₃ x y z a b c u v w) (mul_pos hx hm)
  · intro hz
    rw [hz,mul_zero] at eq
    have hw : w=0 := by
      by_contra hn
      linarith only [eq,h₁,h₂,mul_pos (mul_pos hx hd) (sq_pos_of_ne_zero hn)]
    have hv : v=0 := by
      have ht : t=0 := by
        by_contra hn
        linarith only [eq,h₁,h₃,sq_pos_of_ne_zero hn]
      unfold t at ht
      rw [hw,mul_zero,add_zero] at ht
      exact (mul_eq_zero.mp ht).resolve_left hm.ne'
    have hu : u=0 := by
      have hs : s=0 := by
        by_contra hn
        linarith only [eq,h₂,h₃,mul_pos hm (sq_pos_of_ne_zero hn)]
      dsimp only [s] at hs
      rw [hw,hv,mul_zero,mul_zero,zero_div,add_zero,add_zero] at hs
      exact (mul_eq_zero.mp hs).resolve_left hx.ne'
    exact ⟨hu,hv,hw⟩

def Use (b : Bool) (t : ℝ) : Prop :=
  61/100 ≤ t ∧ t≤2 ∧ (b=true → t≤313/200)
theorem signs {b : Bool} {t : ℝ} (h : Use b t) :
    Positive (val t (L b)) (val t (Y b)) (val t (Z b))
      (val t (D b)) (val t (E b)) (val t (F b)) := by
  have hp : 0 < val t (L b) ∧ 0 < val t (minor₂ b) ∧ 0 < val t (minor₃ b) := by
    cases b
    · exact ⟨Wide.pivot h.1 h.2.1,Wide.minor2 h.1 h.2.1,Wide.minor3 h.1 h.2.1⟩
    · have he:=h.2.2 rfl
      exact ⟨Short.pivot h.1 he,Short.minor2 h.1 he,Short.minor3 h.1 he⟩
  norm_num [minor₂,minor₃] at hp
  exact ⟨hp.1,sub_pos.mpr hp.2.1,hp.2.2⟩

end
end L128.Paths.Plan
#print axioms L128.Paths.Plan.form_property
#print axioms L128.Paths.Plan.signs
