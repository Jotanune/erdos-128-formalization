import Paths.Uniform

namespace L128.Paths.Kernel
open Finset
noncomputable section
set_option warningAsError true
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
variable {ι : Type*} [Fintype ι] (K : Kernel ι)


theorem supported_eq {f h : ι → ℝ} (he : ∀ i, 0<K.w i → f i=h i) : K.av f = K.av h := by
  apply sum_congr rfl
  intro i _
  rcases (K.nn i).eq_or_lt with hn|hn
  · rw [←hn,zero_mul,zero_mul]
  rw [he i hn]

theorem vanish {f : ι → ℝ} (hf : ∀ i,0 ≤ f i) (h : K.av f=0) {i : ι}
    (hi : 0 < K.w i) : f i=0 := by
  have hh : K.w i*f i ≤ K.av f := single_le_sum (f:=fun a=>K.w a*f a)
    (fun a _=>mul_nonneg (K.nn a) (hf a)) (mem_univ i)
  apply le_antisymm _ (hf i)
  exact nonpos_of_mul_nonpos_right (hh.trans h.le) hi

def centred (i : ι) := K.d i-K.r
def slope (i : ι) := K.av (fun j=>K.W i j*K.centred j)

theorem slope_eq (i : ι) : K.slope i=K.e i-K.d i*K.r := by
  simp only [slope,centred,mul_sub,K.av_sub,←mul_assoc,K.av_mul',e,d]

theorem centre_zero : K.av K.centred=0 := by
  unfold centred
  rw [K.av_sub,K.av_const]
  exact sub_self _

theorem form_value :
    K.av (fun i=>K.slope i*K.centred i) = K.z-2*K.r*K.x+K.r^3 := by
  calc
    _ = K.av (fun i=>K.d i*K.e i-K.r*K.e i-K.r*K.d i^2+K.r^2*K.d i) := by
      apply K.eq_av
      intro i
      simp only [K.slope_eq,centred]
      ring
    _ = _ := by
      simp only [K.av_add,K.av_sub,K.av_mul,K.avg_e]
      unfold z x r
      ring

theorem rayleigh {ξ : ℝ} (h : K.z-2*K.r*K.x+K.r^3 = -ξ*K.V) :
    ξ^2*K.V ≤ K.pair (fun i j=>K.p i j*K.centred i*K.centred j) := by
  rw [K.use_p]
  change _ ≤ K.av (fun i=>K.slope i*K.slope i)
  have he : 0 ≤ K.av (fun i=>K.slope i*K.slope i+2*ξ*(K.slope i*K.centred i)+
       ξ^2*K.centred i^2) := by
    apply K.av_nonneg
    intro i
    dsimp only
    linarith only [sq_nonneg (K.slope i+ξ*K.centred i)]
  have heq : K.av (fun i=>K.centred i^2)=K.V := K.V_eq
  rw [K.av_add,K.av_add,K.av_mul,K.av_mul,K.form_value,heq,h] at he
  linarith only [he]

theorem bessel (t : ℝ) :
    0 ≤ K.u-K.x^2+t^2*K.V^2-
      2*t*K.pair (fun i j=>K.p i j*K.centred i*K.centred j) := by
  have hv : K.av (fun i=>K.centred i^2)=K.V:=K.V_eq
  have hp : K.pair (fun _ _=>K.x^2)=K.x^2 := by simp only [pair,K.av_const]
  have h : 0 ≤ K.pair (fun i j=>K.p i j^2-2*K.x*K.p i j+K.x^2+
       t^2*(K.centred i^2*K.centred j^2)-2*t*(K.p i j*K.centred i*K.centred j)+
       2*t*K.x*(K.centred i*K.centred j)) := by
    apply K.av_nonneg
    intro i
    apply K.av_nonneg
    intro j
    dsimp only
    linarith only [sq_nonneg (K.p i j-K.x-t*K.centred i*K.centred j)]
  simp only [K.pair_add,K.pair_sub,K.pair_mul,K.P_avg,K.prod,hv,K.centre_zero,hp] at h
  unfold u
  linarith only [h]

theorem spectral :
    ∃ ξ, K.x^2+ξ^4 ≤ K.u ∧ K.r*K.x+(K.r-ξ)*K.V ≤ K.z := by
  rcases K.V_nn.eq_or_lt with he|hv
  · have hs : K.av (fun i=>K.centred i^2)=0 := K.V_eq.trans he.symm
    have hz : K.av (fun i=>K.slope i*K.centred i)=0 := by
      refine Eq.trans (K.supported_eq (h:=fun _=>0) ?_) (K.av_const 0)
      intro i hi
      have hh := K.vanish (f:=fun i=>K.centred i^2) (fun _=>sq_nonneg _) hs hi
      dsimp only at hh ⊢
      rw [sq_eq_zero_iff.mp hh,mul_zero]
    rw [K.form_value] at hz
    refine ⟨0,by linarith only [K.bessel 0],?_⟩
    unfold V at *
    linarith only [hz]
  let ξ := -(K.z-2*K.r*K.x+K.r^3)/K.V
  have hx : K.z-2*K.r*K.x+K.r^3= -ξ*K.V := by unfold ξ;field_simp
  have hg := mul_le_mul_of_nonneg_left (K.rayleigh hx)
      (mul_nonneg (by norm_num : (0:ℝ)≤2) (div_nonneg (sq_nonneg ξ) hv.le))
  have hq := add_nonneg (K.bessel (ξ^2/K.V)) (sub_nonneg.mpr hg)
  refine ⟨ξ,?_,?_⟩
  · have hq' : 0 ≤ K.u-K.x^2+(ξ^2/K.V)^2*K.V^2-2*(ξ^2/K.V)*(ξ^2*K.V) := by
      linarith only [hq]
    rw [←mul_pow,div_mul_cancel₀ _ hv.ne',mul_assoc,←mul_assoc (ξ^2/K.V)] at hq'
    have hz : ξ^2/K.V*ξ^2*K.V=ξ^4 := by field_simp;ring
    rw [hz] at hq'
    linarith only [hq']
  · unfold V at *
    linarith only [hx]

end
end L128.Paths.Kernel
#print axioms L128.Paths.Kernel.form_value
#print axioms L128.Paths.Kernel.rayleigh
#print axioms L128.Paths.Kernel.bessel
#print axioms L128.Paths.Kernel.spectral
