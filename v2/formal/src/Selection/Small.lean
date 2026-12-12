import Selection.Contraction
import Selection.FinalGap

namespace L128.Selection
open Erdos128 L128.Universal L128.Universal.Fill
open scoped Classical
noncomputable section
set_option warningAsError true
set_option maxHeartbeats 600000
universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V} {H : V → ℝ} {a M : ℝ}


open Finset
variable {k s : ℝ}

theorem Small.complement_bound (h : Small G H k s) :
    -selfCross G H k s ≤ s*(1-s)^2-2*(1-s)*sig G H k s := by
  let f (v : V) := (1-s)*unit H k v-drift G H k s v
  have hn (v : V) : 0 ≤ f v := by
    unfold f drift delta
    linarith only [mul_nonneg (h.norm.1 v) (sub_nonneg.mpr (h.hd v))]
  have hi := energy_nonneg G hn
  unfold f at hi
  rw [energy_sub,energy_scale,interaction_symm,interaction_scale] at hi
  have he : k*interaction G (drift G H k s) (unit H k) = sig G H k s := by
    have hh := h.shift
    rw [h.drift_scaled,interaction_symm,interaction_scale,interaction_symm] at hh
    exact hh
  rw [h.drift_cross]
  linarith only [mul_nonneg h.hp.le hi,congrArg (fun x=>(1-s)*x) he,
    congrArg (fun x=>(1-s)^2*x) h.energy_scaled]

theorem Small.linear_bound (h : Small G H k s) :
    quadratic G H k s ≤ -s^3+(1-3*s)*sig G H k s - 3*selfCross G H k s := by
  have hn : 0 ≤ sig G H k s :=
    sum_nonneg fun v _=>mul_nonneg (h.norm.1 v) (sq_nonneg _)
  have ht : -2*crossTilt G H k s ≤ sig G H k s := by
    apply le_of_mul_le_mul_left _ (show 0 < k-1 by linarith only [h.hk])
    linarith only [h.tilt_bound,mul_le_mul_of_nonneg_right h.hk hn]
  unfold quadratic
  linarith only [ht,mul_le_mul_of_nonneg_left h.penalty_bound h.range.1]

theorem Small.quadratic_bound (h : Small G H k s) :
    (3-2*s)*quadratic G H k s ≤ -(3-2*s)*s^3+(4-3*s)*s*(1-s)^2 := by
  have h₁ : 0 ≤ 5-3*s := by linarith only [h.range.2]
  have h₂ : 0 ≤ 4-3*s := by linarith only [h.range.2]
  have h₃ : 0 ≤ 3-2*s := by linarith only [h.range.2]
  linarith only [mul_le_mul_of_nonneg_left h.self_bound h₁,
    mul_le_mul_of_nonneg_left h.complement_bound h₂,
    mul_le_mul_of_nonneg_left h.linear_bound h₃]

theorem small_scalar {t : ℝ} (hl : 16/27 ≤ s) (hu : s ≤ 1)
    (ht : (3-2*s)*t ≤ -(3-2*s)*s^3+(4-3*s)*s*(1-s)^2) :
    s+strength s^2*t < 16/27 := by
  let L : ℝ := max 3 (5-3*s)
  have hp : 0 < L := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hd : 0 < 3-2*s := by linarith
  have hw : 0 < (16/27-s)*(3-2*s)*L^2+4*s^3*(3-2*s)-4*(4-3*s)*s*(1-s)^2 := by
    unfold L
    rcases le_total s (2/3) with h|h
    · rw [max_eq_right (by linarith only [h])]
      linarith only [last_gap_low s hl h]
    · rw [max_eq_left (by linarith only [h])]
      linarith only [last_gap_high s h hu]
  apply lt_of_mul_lt_mul_left _ hd.le
  change (3-2*s)*(s+(2/L)^2*t)<_
  field_simp
  apply (div_lt_iff₀ (show 0 < L^2 by positivity)).mpr
  linarith only [ht,hw]

theorem Small.tilt_law (h : Small G H k s) (tf : TriangleFree G) (hl : 16/27 ≤ s) :
    Model G H 1 (1/k) (8/(27*k)) := by
  refine ⟨V,inferInstance,prob G H k s,atom G H k s,h.probability,h.feasible,h.atom_avg,?_⟩
  apply scaled_cost h.hp
  rw [h.variance_identity tf]
  exact (small_scalar hl h.range.2 h.quadratic_bound).le

theorem small (h : UnitData G H k s) (tf : TriangleFree G) (hk : 3 ≤ k) :
    Model G H 1 (1/k) (8/(27*k)) := by
  have h' : Small G H k s := ⟨h,hk⟩
  rcases le_total (16/27) s with hl|hl
  · exact h'.tilt_law tf hl
  · apply Model.deterministic
    · refine ⟨fun v=>⟨h'.norm.1 v,mul_le_of_le_one_left (h.hn v)
        ((div_le_one h.hp).mpr (by linarith))⟩,h'.norm.2⟩
    · apply scaled_cost h.hp
      rw [←energy_scale]
      exact h'.energy_scaled.trans_le hl

end
end L128.Selection
#print axioms L128.Selection.Small.complement_bound
#print axioms L128.Selection.Small.linear_bound
#print axioms L128.Selection.Small.quadratic_bound
#print axioms L128.Selection.small_scalar
#print axioms L128.Selection.Small.tilt_law
#print axioms L128.Selection.small
