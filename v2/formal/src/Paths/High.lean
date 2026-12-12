import Paths.Degree

namespace L128.Paths.Kernel
open Finset
noncomputable section
set_option warningAsError true
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
variable {ι : Type*} [Fintype ι] (K : Kernel ι)


theorem supported_pair_mono {f g : ι → ι → ℝ}
    (h : ∀ i j, 0<K.w i → 0<K.w j → f i j ≤ g i j) :
    K.pair f ≤ K.pair g := by
  apply sum_le_sum
  intro i _
  rcases (K.nn i).eq_or_lt with he|hi
  · rw [←he,zero_mul,zero_mul]
  apply mul_le_mul_of_nonneg_left _ hi.le
  apply sum_le_sum
  intro j _
  rcases (K.nn j).eq_or_lt with he|hj
  · rw [←he,zero_mul,zero_mul]
  exact mul_le_mul_of_nonneg_left (h i j hi hj) hj.le

theorem path_lower : K.r^3 ≤ K.z := by
  have he : K.pair (fun i j=>K.W i j*(1/K.d j)) ≤ 1 := by
    rw [K.W_right]
    simpa only [K.W_left] using K.reciprocal
  have h : K.pair (fun i j=>3*K.r^2*K.W i j) ≤ K.pair (fun i j=>
      K.W i j*K.d j*K.d i+K.r^3*(K.W i j*(1/K.d i)+K.W i j*(1/K.d j))) := by
    apply K.supported_pair_mono
    intro i j hi hj
    dsimp only
    rcases (K.bounds i j).1.eq_or_lt with hw|hw
    · simp [←hw]
    have di := (mul_pos hj hw).trans_le (K.charged i j)
    have dj := (mul_pos hi (show 0<K.W j i by rw [K.sym];exact hw)).trans_le (K.charged j i)
    linarith only [mul_le_mul_of_nonneg_left (degree_amgm di dj K.r_nn) hw.le]
  rw [K.pair_mul,K.one,K.pair_add,K.pair_mul,K.pair_add,K.wdd] at h
  have hh := mul_le_mul_of_nonneg_left (add_le_add K.reciprocal he) (pow_nonneg K.r_nn 3)
  linarith only [h,hh]

theorem path_upper : 2*(K.z-K.u) ≤ K.r^2-2*K.z := by
  have h : 0 ≤ K.edge (fun i j k=>K.d i-(K.p i j+K.p i k)) := by
    apply K.av_nonneg
    intro i
    apply K.av_nonneg
    intro j
    apply K.av_nonneg
    intro k
    dsimp only
    rcases (K.bounds j k).1.eq_or_lt with hw|hw
    · simp only [←hw,mul_zero,zero_mul,le_refl]
    have hf := triple_zero K.w K.W K.nn K.bounds K.tf i j k hw
    rw [←K.p_eq,←K.d_eq] at hf
    exact mul_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr (K.bounds i j).2)
      (sub_nonneg.mpr (K.bounds i k).2)) hw.le) (sub_nonneg.mpr hf)
  rw [K.edge_sub,K.ei,K.edge_add,K.ep,K.eqp] at h
  linarith only [h]

theorem high (hr : 2/5 ≤ K.r) :
    K.z-K.u+2/25*K.V+K.J/100 ≤ 11/100*K.x := by
  have hh := mul_le_mul_of_nonneg_right hr (sq_nonneg K.r)
  have hv := K.V_nn
  unfold V at *
  linarith only [K.path_upper,K.path_lower,K.J_le,hh,hv]

end
end L128.Paths.Kernel
#print axioms L128.Paths.Kernel.path_lower
#print axioms L128.Paths.Kernel.path_upper
#print axioms L128.Paths.Kernel.high
