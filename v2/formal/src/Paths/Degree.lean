import Paths.Low

namespace L128.Paths.Kernel
open Finset
noncomputable section
set_option warningAsError true
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
variable {ι : Type*} [Fintype ι] (K : Kernel ι)


theorem r_nn : 0 ≤ K.r := K.av_nonneg fun i=>(K.degree i).1
theorem x_nn : 0 ≤ K.x := K.av_nonneg fun _=>sq_nonneg _
theorem z_nn : 0 ≤ K.z := K.av_nonneg fun i=>
  mul_nonneg (K.degree i).1 (K.av_nonneg fun j=>mul_nonneg (K.bounds i j).1 (K.degree j).1)

theorem one : K.pair K.W=K.r := rfl
theorem dx : K.pair (fun i j=>K.W i j*K.d i)=K.x := by
  rw [K.W_left K.d]
  simp only [x,pow_two]

theorem V_eq : K.av (fun i=>(K.d i-K.r)^2)=K.V := by
  calc
    _ = K.av (fun i=>K.d i^2-2*K.r*K.d i+K.r^2) := by apply K.eq_av;intro i;ring
    _ = _ := by
      rw [K.av_add,K.av_sub,K.av_mul,K.av_const]
      unfold V x r
      ring

theorem V_nn : 0 ≤ K.V := by rw [←K.V_eq]; exact K.av_nonneg fun _=>sq_nonneg _

theorem J_nn : 0 ≤ K.J := by
  have h : K.pair (fun i j=>K.W i j*K.d i^2)=K.y := by
    rw [K.W_left]
    apply K.eq_av
    intro i
    ring
  have g : K.pair (fun i j=>K.W i j*K.d j^2)=K.y := by
    rw [K.W_right]
    apply K.eq_av
    intro i
    ring
  have hh : 2*K.J=K.pair (fun i j=>K.W i j*(K.d i-K.d j)^2) := by
    rw [show 2*K.J=K.y+K.y-2*K.z by unfold J;ring,←K.wdd]
    calc
      _ = K.pair (fun i j=>K.W i j*K.d i^2)+K.pair (fun i j=>K.W i j*K.d j^2)-
        2*K.pair (fun i j=>K.W i j*K.d j*K.d i) := by rw [h,g]
      _ = _ := by
        rw [←K.pair_add,←K.pair_mul,←K.pair_sub]
        apply K.eq_pair
        intro i j
        ring
  have hp : 0 ≤ 2*K.J := by
    rw [hh]
    exact K.av_nonneg fun i=>K.av_nonneg fun j=>mul_nonneg (K.bounds i j).1 (sq_nonneg _)
  linarith only [hp]

theorem J_le : K.J≤K.x := by
  have h : K.y≤K.x := by
    apply K.av_mono
    intro i
    dsimp only
    rw [pow_succ]
    exact mul_le_of_le_one_right (sq_nonneg _) (K.degree i).2
  exact (sub_le_self _ K.z_nn).trans h

private theorem ordered_amgm {x y r : ℝ} (hx : 0 ≤ x) (h : x≤y) (hr : 0 ≤ r) :
    0 ≤ x^2*y^2+r^3*(x+y)-3*r^2*x*y := by
  rcases le_total r x with h₁|h₁
  · have hh : r*(y-r) ≤ x*y-r^2 := by nlinarith only [mul_le_mul_of_nonneg_right h₁ (hx.trans h)]
    have hk : r*(x-r) ≤ r*(y-r) := mul_le_mul_of_nonneg_left (by linarith only [h]) hr
    have hu := mul_nonneg hr (sub_nonneg.mpr h₁)
    have hl := mul_le_mul (hk.trans hh) hh (hu.trans hk) (hu.trans (hk.trans hh))
    linarith only [hl]
  rcases le_total y r with h₂|h₂
  · have hh : r*(r-x) ≤ r^2-x*y := by nlinarith only [mul_le_mul_of_nonneg_left h₂ hx]
    have hk : r*(r-y) ≤ r*(r-x) := mul_le_mul_of_nonneg_left (by linarith only [h]) hr
    have hu := mul_nonneg hr (sub_nonneg.mpr h₂)
    have hl := mul_le_mul hh (hk.trans hh) hu (hu.trans (hk.trans hh))
    linarith only [hl]
  · have hpos := mul_nonneg (sq_nonneg r) (mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr h₂))
    linarith only [hpos,sq_nonneg (x*y-r^2)]

theorem degree_amgm {x y r : ℝ} (hx : 0 < x) (hy : 0 < y) (hr : 0 ≤ r) :
    3*r^2 ≤ y*x + r^3*(1/x+1/y) := by
  have hh : 0 ≤ x^2*y^2+r^3*(x+y)-3*r^2*x*y := by
    rcases le_total x y with h|h
    · exact ordered_amgm hx.le h hr
    · linarith only [ordered_amgm hy.le h hr]
  field_simp
  apply (le_div_iff₀ (mul_pos hx hy)).mpr
  linarith only [hh]

theorem reciprocal : K.pair (fun i j=>K.W i j*(1/K.d i)) ≤ 1 := by
  rw [K.W_left]
  refine le_trans ?_ (K.av_const 1).le
  apply K.av_mono
  intro i
  dsimp only
  by_cases h : K.d i=0
  · rw [h,zero_mul];norm_num
  rw [mul_div_cancel₀ _ h]

theorem charged (i j : ι) : K.w j*K.W i j ≤ K.d i :=
  single_le_sum (f:=fun a=>K.w a*K.W i a) (fun a _=>mul_nonneg (K.nn a) (K.bounds i a).1)
    (mem_univ j)

end
end L128.Paths.Kernel
#print axioms L128.Paths.Kernel.V_nn
#print axioms L128.Paths.Kernel.J_nn
#print axioms L128.Paths.Kernel.degree_amgm
#print axioms L128.Paths.Kernel.reciprocal
