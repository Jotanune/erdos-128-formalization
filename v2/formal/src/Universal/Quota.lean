import Universal.SignedHalf
import Universal.SmallQuota

/-! The two remaining quota intervals. Rational Bernstein checks cover
the complete closed intervals, with the original constants. -/
namespace L128.Universal.Fill
open Erdos128 Bernstein
noncomputable section
set_option maxHeartbeats 600000
universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V} {μ : V → ℝ} {z : ℝ}

theorem high_polynomial {r : ℝ} (hl : 3/8 ≤ r) (hu : r ≤ 1/2) :
    0 ≤ 81/400 - 533*r/400 + 5*r^2/2 - r^3 := by
  apply certify [21/12800,1/50,181/3200,29/800] (by norm_num [check])
    (show 0 ≤ 8*r-3 by linarith) (by linarith)
  norm_num [eval]
  ring

theorem quota_polynomial (hl : 1/2 ≤ z) (hu : z ≤ 1) :
    (2*z-1)/4 + 9/50*(1-z)^2 ≤ 3*z^3/8 := by
  rw [← sub_nonneg]
  rcases le_or_gt z (5/8) with h|h
  · apply certify [3/1600,1/1280,49/25600,383/102400] (by norm_num [check])
      (show 0 ≤ 8*z-4 by linarith) (by linarith)
    norm_num [eval]
    ring
  rcases le_or_gt z (3/4) with t|t
  · apply certify [383/102400,1051/51200,973/25600,281/12800] (by norm_num [check])
      (show 0 ≤ 8*z-5 by linarith) (by linarith)
    norm_num [eval]
    ring
  · apply certify [281/12800,389/3200,7/32,1/8] (by norm_num [check])
      (show 0 ≤ 4*z-3 by linarith) (by linarith)
    norm_num [eval]
    ring

theorem signed_model {D C : ℝ} (tf : TriangleFree G) (hμ : Normalized μ)
    (hd : ∀ v, weightedDegree G μ v ≤ D)
    (hc : density G μ*(1-2*density G μ)/2 + (D-density G μ)*variance G μ +
      density G μ*J G μ/2 ≤ 4*C*((1-density G μ)^2 + variance G μ + J G μ)) :
    Model G μ (1/2) (1/2) C := by
  refine ⟨V × Bool,inferInstance,πsign G μ,Fsign G μ,sign_normalized G hμ,
    sign_feasible G hμ,sign_marginal G hμ,?_⟩
  have ht := tilted_bound hμ hd
  apply le_of_mul_le_mul_left _ (mul_pos (by norm_num : (0:ℝ)<4) (Z_pos G hμ))
  rw [sign_cost tf hμ,Z_eq G hμ]
  unfold variance density at *
  linarith only [ht,hc]

theorem signed_high (tf : TriangleFree G) (hμ : Normalized μ)
    (hr : 3/8 ≤ density G μ) : Model G μ (1/2) (1/2) (9/200) := by
  apply signed_model tf hμ (degree_le G hμ)
  have hu : density G μ ≤ 1/2 := by
    unfold density
    linarith only [weighted_mantel_normalized G tf hμ]
  have hv := mul_le_mul_of_nonneg_left (variance_bound tf hμ)
    (show 0 ≤ 1-density G μ-9/50 by linarith only [hu])
  have hj := mul_le_mul_of_nonneg_left (J_bound tf hμ)
    (show 0 ≤ density G μ/2-9/50 by linarith only [hr])
  linarith only [hv,hj,high_polynomial hr hu]

theorem signed_middle (tf : TriangleFree G) (hμ : Normalized μ)
    (hz : z ≤ 1/2) (hr : 3*z/4 ≤ density G μ)
    (hd : ∀ v, weightedDegree G μ v ≤ z) : Model G μ (1/2) (1/2) (1/32) := by
  apply signed_model tf hμ hd
  rw [J_zero (fun v => (hd v).trans hz)]
  have hv := mul_le_mul_of_nonneg_right
    (show z - density G μ ≤ 1/8 by linarith only [hz,hr]) (variance_nonneg G hμ)
  linarith only [hv,sq_nonneg (1-3*density G μ)]

theorem large_quota (tf : TriangleFree G) (hμ : Normalized μ) (hl : 1/2 ≤ z)
    (hu : z ≤ 1) (hr : 3*z/4 ≤ density G μ) : Model G μ z z (3*z^3/8) := by
  have hs := signed_high tf hμ (by linarith only [hl,hr])
  have ha := hs.affine hμ 1 (-2*(1-z)) zero_le_one le_rfl (by linarith) (by linarith)
  rw [show (1:ℝ)+ -2*(1-z)*(1/2) = z by ring] at ha
  apply ha.weaken
  have he := mul_le_mul_of_nonneg_left (weighted_mantel_normalized G tf hμ)
    (show 0 ≤ 2*z-1 by linarith)
  linarith only [he,quota_polynomial hl hu]

theorem middle_quota (tf : TriangleFree G) (hμ : Normalized μ) (hl : 1/3 ≤ z)
    (hu : z ≤ 1/2) (hr : 3*z/4 ≤ density G μ)
    (hd : ∀ v, weightedDegree G μ v ≤ z) : Model G μ z z (3*z^3/8) := by
  have hs := signed_middle tf hμ hu hr hd
  have ha := hs.affine hμ 0 (2*z) le_rfl zero_le_one (by linarith) (by linarith)
  rw [show (0:ℝ) + 2*z*(1/2) = z by ring] at ha
  apply ha.weaken
  linarith only [mul_le_mul_of_nonneg_left hl (sq_nonneg z)]

theorem quota (tf : TriangleFree G) (hμ : Normalized μ) (hl : 0 ≤ z)
    (hu : z ≤ 1) (hd : z ≤ 1/2 → ∀ v, weightedDegree G μ v ≤ z) :
    Model G μ z z (3*z^3/8) := by
  rcases le_or_gt (density G μ) (3*z/4) with hr|hr
  · exact proportional_quota hμ hl hu hr
  rcases le_or_gt (1/2) z with h|h
  · exact large_quota tf hμ h hu hr.le
  rcases le_or_gt (1/3) z with t|t
  · exact middle_quota tf hμ t h.le hr.le (hd h.le)
  · exact small_quota tf hμ t.le (hd h.le)
end
end L128.Universal.Fill
#print axioms L128.Universal.Fill.quota
