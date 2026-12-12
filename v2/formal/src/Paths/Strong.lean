import Paths.Space

namespace L128.Paths.Kernel
open Finset
noncomputable section
set_option warningAsError true
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
variable {ι : Type*} [Fintype ι] (K : Kernel ι)

/-- Labels 1,3,2,4 are drawn in this order, all with replacement. -/
def path₄ := K.pair (fun i k=>K.pair fun j l=>
  K.W i j*K.W j k*K.W k l*(1-K.W i k)*(1-K.W j l)*(1-K.W i l))
def path₃ := K.tr fun j i k=>K.W i j*K.W j k*(1-K.W i k)

theorem chord (i j k : ι) :
    K.W i j*K.W j k*(1-K.W i k)=K.W i j*K.W j k := by
  have ht := K.tf i k j
  rw [K.sym k j] at ht
  rw [mul_sub,mul_one,mul_comm _ (K.W i k),ht,sub_zero]

theorem path₃_eq : K.path₃=K.x := by
  unfold path₃ tr
  apply K.eq_av
  intro j
  simp only [K.chord,K.av_mul,K.av_mul',K.average_col]
  change K.d j*K.d j=K.d j^2
  ring

theorem strip (i j k l : ι) :
    K.W i j*K.W j k*K.W k l*(1-K.W i k)*(1-K.W j l)*(1-K.W i l)=
    (K.W i j*K.W k j)*(K.W k l-K.W i l*K.W k l) := by
  rw [mul_right_comm _ (K.W k l),K.chord, mul_assoc (K.W i j),mul_assoc (K.W i j),
    K.chord,K.sym j k]
  ring

theorem path₄_eq : K.path₄=K.z-K.u := by
  have F (i k : ι) : K.pair (fun j l=>
      K.W i j*K.W j k*K.W k l*(1-K.W i k)*(1-K.W j l)*(1-K.W i l)) =
      K.p i k*K.d k-K.p i k^2 := by
    simp only [pair,K.strip,K.av_mul,K.av_mul',K.av_sub]
    change K.p i k*(K.d k-K.p i k)=_
    ring
  unfold path₄
  simp only [F]
  simp only [pair,K.av_sub,u]
  congr 1
  rw [K.swap]
  apply K.eq_av
  intro k
  rw [K.av_mul']
  simp_rw [K.p_sym _ k,K.avg_p]
  exact mul_comm _ _

end
end L128.Paths.Kernel
#print axioms L128.Paths.Kernel.path₃_eq
#print axioms L128.Paths.Kernel.path₄_eq
