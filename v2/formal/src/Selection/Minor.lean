import Selection.Big
import Selection.MinorGap

namespace L128.Selection
open Erdos128 L128.Universal L128.Universal.Fill
open scoped Classical
noncomputable section
set_option warningAsError true
set_option maxHeartbeats 600000
universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V} {H : V → ℝ} {a M : ℝ}


open Finset
variable {A B : V → ℝ} {a r z : ℝ}

theorem minor_endpoints (hz : 1/2 ≤ z) (hu : z ≤ 1) :
    (2*z-1)*((1-z)/2)+(1-z)^2/8 < 8*z^3/27 ∧
    (2*z-1)*(49/256)+(1-z)^2/8 < 8*z^3/27 ∧ (2*z-1)*(1/4) ≤ 8*z^3/27 := by
  have hp : 0 < z := by linarith
  have hl : 1 ≤ 1/z := (one_le_div hp).mpr hu
  have ht : 1/z ≤ 2 := (div_le_iff₀ hp).mpr (by linarith)
  have he : 2*(1/z)^3*(8*z^3/27) = 16/27 := by field_simp; ring
  have ho : 0 < 2*(1/z)^3 := by positivity
  refine ⟨?_,?_,?_⟩
  · apply lt_of_mul_lt_mul_left _ ho.le
    rw [he,show 2*(1/z)^3*((2*z-1)*((1-z)/2)+(1-z)^2/8) =
      (1/z)*(1/z-1)*(2-1/z)+(1/z)*(1/z-1)^2/4 by field_simp; ring]
    exact first_gap _ hl ht
  · apply lt_of_mul_lt_mul_left _ ho.le
    rw [he,show 2*(1/z)^3*((2*z-1)*(49/256)+(1-z)^2/8) =
      2*(1/z)^2*(2-1/z)*(49/256)+(1/z)*(1/z-1)^2/4 by field_simp; ring]
    exact second_gap _ hl ht
  · linarith only [mul_nonneg (sq_nonneg (3-4*z)) (show 0 ≤ 3+2*z by linarith)]

/-- A secant bound replaces the square-root convexity step. -/
theorem exterior_secant {m b : ℝ} (hr : 0 < r)
    (hl : 49/256 ≤ m) (hu : m ≤ 1/4) (hd : m+b ≤ r*(1-r)) :
    b/r ≤ 32/15*(1/4-m) := by
  apply (div_le_iff₀ hr).mpr
  rcases le_total r (15/32) with h|h
  · linarith only [hd,sq_nonneg (r-7/16),
      mul_le_mul_of_nonneg_left hl (show 0 ≤ 15-32*r by linarith)]
  · linarith only [hd,sq_nonneg (r-1/2),
      mul_le_mul_of_nonneg_left hu (show 0 ≤ 32*r-15 by linarith)]

theorem exterior_bound {m b : ℝ} (hz : 1/2 ≤ z) (hu : z ≤ 1) (hr : 0 < r)
    (hl : 49/256 ≤ m) (hm : m ≤ 1/4) (hd : m+b ≤ r*(1-r)) :
    (2*z-1)*m+(1-z)^2*(b/r) ≤ 8*z^3/27 := by
  have h := mul_le_mul_of_nonneg_left (exterior_secant hr hl hm hd) (sq_nonneg (1-z))
  have hi := (minor_endpoints hz hu).2
  rcases le_total (2*z-1) (32/15*(1-z)^2) with hc|hc
  · linarith only [h,hi.1,mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr hc)]
  · linarith only [h,hi.2,mul_le_mul_of_nonneg_left hm (sub_nonneg.mpr hc)]

theorem Split.omit (h : Split G H A B a r) (hm : a+r=1)
    (ho : 0 < 1-z) (ha : 1-z ≤ a) (hr : 1-z ≤ r) :
    Model G H z z ((2*z-1)*energy G H+(1-z)^2*(energy G B/r)) := by
  have hp := ho.trans_le ha
  have hq := ho.trans_le hr
  have hi := h.portion (div_nonneg ho.le hp.le) ((div_le_one hp).mpr ha)
    (y:=0) le_rfl (by norm_num) (c:=1-z) (by rw [div_mul_cancel₀ _ hp.ne']; ring)
  have hj := h.portion (x:=0) le_rfl (by norm_num) (div_nonneg ho.le hq.le)
    ((div_le_one hq).mpr hr) (c:=1-z) (by rw [div_mul_cancel₀ _ hq.ne']; ring)
  have heq (v : V) :
      a*((1-z)/a*A v+0*B v)+r*(0*A v+(1-z)/r*B v)=(1-z)*H v := by
    rw [←h.join v]
    field_simp
    ring
  have hsum : ∑ v,H v = 1 := by
    simp only [←h.join,sum_add_distrib,h.massA,h.massB,hm]
  have hs := complement (mix_two G a r hp.le hq.le hm hi hj heq) hsum
  rw [h.cost,h.cost,show 1-(1-z)=z by ring] at hs
  apply hs.weaken
  apply le_of_eq
  field_simp
  ring

end
end L128.Selection
#print axioms L128.Selection.minor_endpoints
#print axioms L128.Selection.exterior_secant
#print axioms L128.Selection.exterior_bound
#print axioms L128.Selection.Split.omit
