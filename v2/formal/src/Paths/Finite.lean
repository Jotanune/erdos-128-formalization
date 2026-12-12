import Paths.Collision
/-! The finite weighted coincidence correction for arbitrary real edge
intensities, derived from the support condition. -/
namespace L128.Paths
open Finset
noncomputable section

def price (v g d e p : ℝ) :=
  (v-3+3*g)*d - 2*(v-3/2)*(d-p) - 2*(1/2-g)*(e-d)

def residual (v g d e f p q r T : ℝ) :=
  v*T - (p+q+r) + g*(d+e+f)

theorem triple_bound {v g d e f p q r T s : ℝ}
    (hv : 2 ≤ v) (hg : g ≤ 1/2) (hd : 0 ≤ d) (he : 0 ≤ e) (hf : 0 ≤ f)
    (hs : 0 ≤ s) (hs' : s ≤ 1) (hp : p+q-d ≤ T) (hq : 2*(r-T) ≤ e+f-p-q)
    (hz : 0 < s → p+q ≤ d) :
    price v g d e p + price v g d f q ≤ 2*(1-s)*residual v g d e f p q r T := by
  let L := price v g d e p + price v g d f q
  let R := residual v g d e f p q r T
  have H : L ≤ 2*R := by
    unfold L price R residual
    linarith only [hq, mul_le_mul_of_nonneg_left hp (show 0 ≤ v-1 by linarith)]
  rcases hs.eq_or_lt with h | h
  · rw [← h,sub_zero,mul_one]
    exact H
  have H' : L ≤ 0 := by
    unfold L price
    linarith only [mul_le_mul_of_nonneg_left (hz h) (show 0 ≤ v-3/2 by linarith),
      mul_nonneg (sub_nonneg.mpr hg) (add_nonneg (add_nonneg hd he) hf)]
  change L ≤ 2*(1-s)*R
  linarith only [mul_le_mul_of_nonneg_left H (sub_nonneg.mpr hs'),
    mul_nonpos_of_nonneg_of_nonpos hs H']

variable {ι : Type*} [Fintype ι]
variable (w : ι → ℝ) (W : ι → ι → ℝ)

def d (i : ι) := ∑ a, w a*W i a
def p (i j : ι) := ∑ a, w a*W i a*W j a
def T (i j k : ι) := ∑ a, w a*W i a*W j a*W k a

variable (hw : ∀ i, 0 ≤ w i) (hW : ∀ i j, 0 ≤ W i j ∧ W i j ≤ 1)
         (tf : ∀ j k a, W j k * (W j a * W k a) = 0)
include hw hW

theorem d_nonneg (i : ι) : 0 ≤ d w W i :=
  sum_nonneg (fun a _ => mul_nonneg (hw a) (hW i a).1)

theorem p_bounds (i j : ι) : 0 ≤ p w W i j ∧ p w W i j ≤ d w W i := by
  have h := fun a => mul_nonneg (hw a) (hW i a).1
  exact ⟨sum_nonneg (fun a _ => mul_nonneg (h a) (hW j a).1),
    sum_le_sum (fun a _ => mul_le_of_le_one_right (h a) (hW j a).2)⟩

theorem triple_lower (i j k : ι) :
    p w W i j + p w W i k - d w W i ≤ T w W i j k := by
  unfold p d T
  rw [← sum_add_distrib, ← sum_sub_distrib]
  refine sum_le_sum fun a _ => ?_
  have h := mul_nonneg (mul_nonneg (hw a) (hW i a).1)
    (mul_nonneg (sub_nonneg.mpr (hW j a).2) (sub_nonneg.mpr (hW k a).2))
  linarith only [h]

theorem triple_upper (i j k : ι) :
    2*(p w W j k - T w W i j k) ≤ d w W j + d w W k - p w W i j - p w W i k := by
  unfold p d T
  rw [← sum_sub_distrib,mul_sum,← sum_add_distrib,← sum_sub_distrib,← sum_sub_distrib]
  refine sum_le_sum fun a _ => ?_
  have h := mul_nonneg (mul_nonneg (hw a) (sub_nonneg.mpr (hW i a).2))
    (add_nonneg (mul_nonneg (hW j a).1 (sub_nonneg.mpr (hW k a).2))
      (mul_nonneg (hW k a).1 (sub_nonneg.mpr (hW j a).2)))
  linarith only [h]

include tf

theorem triple_zero (i j k : ι) (h : 0 < W j k) :
    p w W i j + p w W i k ≤ d w W i := by
  have hr : T w W i j k = 0 := by
    refine sum_eq_zero fun a _ => ?_
    have ha := (mul_eq_zero.mp (tf j k a)).resolve_left h.ne'
    rw [mul_assoc (w a * W i a),ha,mul_zero]
  linarith only [hr,triple_lower w W hw hW i j k]

def B (v g : ℝ) (i j : ι) :=
  price v g (d w W i) (d w W j) (p w W i j)
def R (v g : ℝ) (i j k : ι) :=
  residual v g (d w W i) (d w W j) (d w W k)
    (p w W i j) (p w W i k) (p w W j k) (T w W i j k)
def ν (i j : ι) := w j * (1-W i j)

theorem correction {v g s k : ℝ}
    (hv : 2 ≤ v) (hg : g ≤ 1/2) (hs : s ≤ 1/2) (hk : 0 ≤ k) :
    (2*k/(1-s)^2) *
      (∑ i, w i * ∑ j, ν w W i j * (p w W i j - s * d w W i)^2 * B w W v g i j) ≤
    (∑ i, w i * ∑ j, ν w W i j *
      ∑ a, ν w W i a * (1-W j a) * R w W v g i j a ^ 2)
      + k^2 * ∑ i, w i * d w W i ^ 4 := by
  have hs' : 0 < 1-s := by linarith
  have hk' := div_nonneg hk (sq_nonneg (1-s))
  rw [mul_div_assoc,mul_sum,mul_sum (a:=k^2),← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  let f (j : ι) := (p w W i j - s * d w W i)^2
  have hd := d_nonneg w W hw hW i
  have hf : ∀ j, 0 ≤ f j ∧ f j ≤ ((1-s) * d w W i)^2 := by
    intro j
    obtain ⟨h0,h1⟩ := p_bounds w W hw hW i j
    exact ⟨sq_nonneg _,sq_le_sq' (by linarith [mul_le_mul_of_nonneg_right hs hd])
      (by linarith)⟩
  have hν : ∀ j, 0 ≤ ν w W i j := fun j => mul_nonneg (hw j) (sub_nonneg.mpr (hW i j).2)
  have he := collision (ν w W i) f (B w W v g i) (fun j a => 1-W j a)
    (R w W v g i) hk' hν hf (fun j a => ⟨sub_nonneg.mpr (hW j a).2,
      sub_le_self _ (hW j a).1⟩) (fun j a =>
        triple_bound hv hg hd (d_nonneg w W hw hW j) (d_nonneg w W hw hW a)
          (hW j a).1 (hW j a).2 (triple_lower w W hw hW i j a) (triple_upper w W hw hW i j a)
          (triple_zero w W hw hW tf i j a))
  have hs2 : k / (1-s)^2 * ((1-s) * d w W i)^2 = k * d w W i ^ 2 := by
    rw [mul_pow,← mul_assoc,div_mul_cancel₀ _ (sq_pos_of_pos hs').ne']
  rw [hs2] at he
  have h := mul_le_mul_of_nonneg_left he (hw i)
  unfold f at h
  linarith only [h]

end
end L128.Paths
#print axioms L128.Paths.correction
