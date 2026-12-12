import Tariff.Transfer

namespace L128.Tariff
open Erdos128 Finset Colours
open scoped Classical
noncomputable section
set_option warningAsError true
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
universe u

def flatPoly (r : Rate) (σ y u d : ℝ) : ℝ :=
  (1+y)*(direct r σ y*d+α r σ*u) + δ r σ*(fresh y*(1+y)*d+y*u)
def extraPoly (r : Rate) (σ y u d : ℝ) : ℝ :=
  (direct r σ y*d+α r σ*u+δ r σ*((fresh y-4*y^3/27)*d+y*u))*(1+y)

variable {r : Rate} {σ X Y y u d : ℝ}
theorem at_price (h : Profile X Y y) (ha : 0≤α r σ) (hb : 0≤δ r σ)
    (hd : 0<d) (hx : u≤X*d)
    (hh : 0≤flatPoly r σ y u d ∨ 0≤extraPoly r σ y u d) :
    0≤score r σ X Y y := by
  have hp : 0<1+y := by linarith only [h.yn]
  have hi := mul_le_mul_of_nonneg_right hx (mul_nonneg ha hp.le)
  unfold score
  apply nonneg_of_mul_nonneg_left _ (mul_pos hd hp)
  rcases hh with hh | hh
  · have hj:=mul_le_mul_of_nonneg_right hx (mul_nonneg hb h.yn)
    have hk:=mul_le_mul_of_nonneg_right h.flat (mul_nonneg hb hd.le)
    unfold flatPoly at hh
    linarith only [hh,hi,hj,hk]
  have hj:=mul_le_mul_of_nonneg_right hx (mul_nonneg (mul_nonneg hb h.yn) hp.le)
  have hk:=mul_le_mul_of_nonneg_right h.extra (mul_nonneg (mul_nonneg hb hd.le) hp.le)
  unfold extraPoly at hh
  linarith only [hh,hi,hj,hk]

def early (r : Rate) (σ y : ℝ) : Prop :=
  0≤flatPoly r σ y (shortN y) (shortD y) ∨ 0≤extraPoly r σ y (shortN y) (shortD y)
def later (r : Rate) (σ y : ℝ) : Prop :=
  0≤flatPoly r σ y (longN y) longD ∨ 0≤extraPoly r σ y (longN y) longD ∨
    0≤flatPoly r σ y (thirdN y) 1 ∨ 0≤extraPoly r σ y (thirdN y) 1

theorem sufficient (ha : 0≤α r σ) (hb : 0≤δ r σ)
    (hr : ∀ t : ℝ, 0≤t → t≤1 → early r σ (edge*t))
    (hl : ∀ t : ℝ, 0≤t → t≤1 → later r σ (edge+(1-edge)*t)) :
    Claim r σ := by
  intro X Y y h
  have he : 0<edge := by unfold edge cutoff;norm_num
  have h₁ : edge<1 := by unfold edge cutoff;norm_num
  rcases le_total y edge with hh|hh
  · have H:=hr (y/edge) (div_nonneg h.yn he.le) (by rwa [div_le_iff₀ he,one_mul])
    rw [mul_div_cancel₀ _ he.ne'] at H
    exact at_price h ha hb (show 0<shortD y from sub_pos.mpr (hh.trans_lt h₁)) (h.low hh) H
  have hh₁:=sub_pos.mpr h₁
  have H:=hl ((y-edge)/(1-edge)) (div_nonneg (sub_nonneg.mpr hh) hh₁.le)
    (by rw [div_le_iff₀ hh₁,one_mul];linarith only [h.y1])
  rw [mul_div_cancel₀ _ hh₁.ne',add_sub_cancel] at H
  rcases H with H|H|H
  · exact at_price h ha hb (show 0<longD by unfold longD edge cutoff;norm_num)
      (h.middle hh) (Or.inl H)
  · exact at_price h ha hb (show 0<longD by unfold longD edge cutoff;norm_num)
      (h.middle hh) (Or.inr H)
  exact at_price h ha hb (by norm_num : (0:ℝ)<1) (by simpa only [mul_one] using h.tail hh) H

end
end L128.Tariff
#check L128.Tariff.at_price
#print axioms L128.Tariff.at_price
#check L128.Tariff.sufficient
#print axioms L128.Tariff.sufficient
