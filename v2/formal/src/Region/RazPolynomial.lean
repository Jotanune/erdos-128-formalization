import Region.Surplus
import Mathlib.Data.Real.Sqrt

/-! The auxiliary polynomial of the sparse case in Razborov, Theorem 3.4.
A direct decomposition around the smaller root replaces the symbolic
worksheet. The three charts cover both equalities x=r and y=r. -/
namespace L128.Raz
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

def Q (t x y : ℝ) :=
  4*(1-x-y)*(1-x-y+2*x*y) - 25*(1-2*y)*((1-2*x)^2+4*x*y)*t -
  50*(1-2*y)*(1-2*x-2*y)*x*y

def threshold : ℝ := (33-Real.sqrt 161)/116

theorem root_data :
    58*threshold^2-33*threshold+4=0 ∧
    87549/500000 < threshold ∧ threshold < 22/125 := by
  have hn := Real.sqrt_nonneg 161
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 161)
  unfold threshold
  refine ⟨by linarith only [hs],?_,?_⟩
  · have hh : Real.sqrt 161 < 33-116*(87549/500000) := by
      by_contra! h
      nlinarith only [h,hs]
    linarith only [hh]
  · have hh : 33-116*(22/125) < Real.sqrt 161 := by
      by_contra! h
      nlinarith only [h,hs,hn]
    linarith only [hh]

theorem monotone {x y a b : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hu : y ≤ 1/4) (h : a ≤ b) :
    Q b x y ≤ Q a x y := by
  unfold Q
  have hp : 0 ≤ 1-2*y := by linarith
  linarith only [mul_le_mul_of_nonneg_left h
    (show 0 ≤ 25*(1-2*y)*((1-2*x)^2+4*x*y) by positivity)]

theorem small {r u v : ℝ} (hroot : 58*r^2-33*r+4=0)
    (hl : 7/40 ≤ r) (hh : r ≤ 22/125) (hu : 0 ≤ u) (hv : 0 ≤ v) (hub : u ≤ 1/50) :
    0 ≤ Q (r-u) (r-u) (r-u-v) := by
  have hsq := mul_self_le_mul_self hu hub
  have hlo := mul_le_mul_of_nonneg_left hl hu
  have hhi := mul_le_mul_of_nonneg_left hh hu
  have h01 : 0 ≤ 3736/841 - 18700/841*r := by linarith only [hl,hh,hu,hub,hsq,hlo,hhi]
  have h02 : 0 ≤ 1316/29 - 4332/29*r - 600*u^2 := by linarith only [hl,hh,hu,hub,hsq,hlo,hhi]
  have h03 : 0 ≤ 200*r - 200*u := by linarith only [hl,hh,hu,hub,hsq,hlo,hhi]
  have h10 : 0 ≤ 17 - 50*r := by linarith only [hl,hh,hu,hub,hsq,hlo,hhi]
  have h11 : 0 ≤ 3096/29 - 9592/29*r := by linarith only [hl,hh,hu,hub,hsq,hlo,hhi]
  have h12 : 0 ≤ - 192 + 1200*r := by linarith only [hl,hh,hu,hub,hsq,hlo,hhi]
  have h20 : 0 ≤ 124 - 348*r := by linarith only [hl,hh,hu,hub,hsq,hlo,hhi]
  have h21 : 0 ≤ - 176 + 1200*r - 400*u := by linarith only [hl,hh,hu,hub,hsq,hlo,hhi]
  have h30 : 0 ≤ 116 := by linarith only [hl,hh,hu,hub,hsq,hlo,hhi]
  have he : Q (r-u) (r-u) (r-u-v) =
      (3736/841 - 18700/841*r)*v +
      (1316/29 - 4332/29*r - 600*u^2)*v^2 +
      (200*r - 200*u)*v^3 +
      (17 - 50*r)*u +
      (3096/29 - 9592/29*r)*u*v +
      (- 192 + 1200*r)*u*v^2 +
      (124 - 348*r)*u^2 +
      (- 176 + 1200*r - 400*u)*u^2*v +
      (116)*u^3 +
      (58*r^2-33*r+4)*(1 - 2*r + 748/841*v + 200/29*v*r - 300/29*v^2 + 6*u - 600/29*u*v) := by
    unfold Q
    ring
  rw [he,hroot,zero_mul,add_zero]
  positivity

theorem straddle {r u v : ℝ} (hroot : 58*r^2-33*r+4=0)
    (hl : 7/40 ≤ r) (hh : r ≤ 22/125) (hu : 0 ≤ u) (hv : 0 ≤ v) (hub : u ≤ 3/40) :
    0 ≤ Q r (r+u) (r-v) := by
  have hsq := mul_self_le_mul_self hu hub
  have hlo := mul_le_mul_of_nonneg_left hl hu
  have hhi := mul_le_mul_of_nonneg_left hh hu
  have h01 : 0 ≤ 3736/841 - 18700/841*r := by linarith only [hl,hh,hu,hub,hsq,hlo,hhi]
  have h02 : 0 ≤ 1316/29 - 4332/29*r := by linarith only [hl,hh,hu,hub,hsq,hlo,hhi]
  have h03 : 0 ≤ 200*r := by linarith only [hl,hh,hu,hub,hsq,hlo,hhi]
  have h10 : 0 ≤ 16/29 + 100/29*r := by linarith only [hl,hh,hu,hub,hsq,hlo,hhi]
  have h11 : 0 ≤ - 214/29 + 2128/29*r - 92*u + 200*u*r := by linarith only [hl,hh,hu,hub,hsq,hlo,hhi]
  have h12 : 0 ≤ 192 - 800*r - 200*u := by linarith only [hl,hh,hu,hub,hsq,hlo,hhi]
  have h13 : 0 ≤ 200 := by linarith only [hl,hh,hu,hub,hsq,hlo,hhi]
  have h20 : 0 ≤ 4 - 8*r := by linarith only [hl,hh,hu,hub,hsq,hlo,hhi]
  have he : Q r (r+u) (r-v) =
      (3736/841 - 18700/841*r)*v +
      (1316/29 - 4332/29*r)*v^2 +
      (200*r)*v^3 +
      (16/29 + 100/29*r)*u +
      (- 214/29 + 2128/29*r - 92*u + 200*u*r)*u*v +
      (192 - 800*r - 200*u)*u*v^2 +
      (200)*u*v^3 +
      (4 - 8*r)*u^2 +
      (58*r^2-33*r+4)*(1 - 2*r + 748/841*v + 200/29*v*r - 300/29*v^2 - 62/29*u + 300/29*u*v) := by
    unfold Q
    ring
  rw [he,hroot,zero_mul,add_zero]
  positivity

theorem large {r u v : ℝ} (hroot : 58*r^2-33*r+4=0)
    (hl : 7/40 ≤ r) (hh : r ≤ 22/125) (hu : 0 ≤ u) (hv : 0 ≤ v) (hub : u ≤ 3/40) :
    0 ≤ Q r (r+u+v) (r+u) := by
  have hsq := mul_self_le_mul_self hu hub
  have hlo := mul_le_mul_of_nonneg_left hl hu
  have hhi := mul_le_mul_of_nonneg_left hh hu
  have h01 : 0 ≤ 16/29 + 100/29*r + 446/29*u - 2592/29*u*r := by linarith only [hl,hh,hu,hub,hsq,hlo,hhi]
  have h02 : 0 ≤ 4 - 8*r := by linarith only [hl,hh,hu,hub,hsq,hlo,hhi]
  have h10 : 0 ≤ - 3272/841 + 21600/841*r := by linarith only [hl,hh,hu,hub,hsq,hlo,hhi]
  have h12 : 0 ≤ 92 - 200*r - 200*u := by linarith only [hl,hh,hu,hub,hsq,hlo,hhi]
  have h20 : 0 ≤ 1646/29 - 6692/29*r := by linarith only [hl,hh,hu,hub,hsq,hlo,hhi]
  have h21 : 0 ≤ 376 - 1200*r - 600*u := by linarith only [hl,hh,hu,hub,hsq,hlo,hhi]
  have h30 : 0 ≤ 284 - 1200*r - 400*u := by linarith only [hl,hh,hu,hub,hsq,hlo,hhi]
  have he : Q r (r+u+v) (r+u) =
      (16/29 + 100/29*r + 446/29*u - 2592/29*u*r)*v +
      (4 - 8*r)*v^2 +
      (- 3272/841 + 21600/841*r)*u +
      (92 - 200*r - 200*u)*u*v^2 +
      (1646/29 - 6692/29*r)*u^2 +
      (376 - 1200*r - 600*u)*u^2*v +
      (284 - 1200*r - 400*u)*u^3 +
      (58*r^2-33*r+4)*(1 - 2*r - 62/29*v - 2546/841*u - 200/29*u*r - 300/29*u*v - 600/29*u^2) := by
    unfold Q
    ring
  rw [he,hroot,zero_mul,add_zero]
  positivity


theorem positive_Q {t x y : ℝ} (ht : 4/25 ≤ t) (htx : t ≤ x) (hu : x ≤ 1/4)
    (hy : 0 ≤ y) (hyx : y ≤ x) (hr : t ≤ threshold) : 0 ≤ Q t x y := by
  obtain ⟨he,h₀,h₁⟩ := root_data
  have hl : 7/40 ≤ threshold := by linarith
  have hm := fun {z} (hz : t ≤ z) =>
    monotone (show 0 ≤ x by linarith) hy (hyx.trans hu) hz
  rcases le_total x threshold with h | h
  · apply le_trans _ (hm htx)
    have hz := small (u := threshold-x) (v := x-y) he hl h₁.le
      (by linarith) (by linarith) (by linarith)
    rwa [sub_sub_cancel,sub_sub_cancel] at hz
  apply le_trans _ (hm hr)
  rcases le_total y threshold with k | k
  · have hz := straddle (u := x-threshold) (v := threshold-y) he hl h₁.le
      (by linarith) (by linarith) (by linarith)
    rwa [add_sub_cancel,sub_sub_cancel] at hz
  · have hz := large (u := y-threshold) (v := x-y) he hl h₁.le
      (by linarith) (by linarith) (by linarith)
    rwa [add_sub_cancel,add_sub_cancel] at hz
end
end L128.Raz
#print axioms L128.Raz.positive_Q
