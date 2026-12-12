import Paths.Gap

namespace L128.Paths.Kernel
open Finset
noncomputable section
set_option warningAsError true
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
variable {ι : Type*} [Fintype ι] (K : Kernel ι)


def tri_cost (v g : ℝ) :=
  v^2*K.w₃+(3*(K.u-2*K.m+K.w₃)+6*(K.c-K.pent))+
  g^2*(3*(K.x-2*K.y-K.r*K.x+K.a+2*K.b)+6*(K.r^2-K.z-2*K.r*K.x+2*K.b+K.c))-
  2*v*(3*K.m)+2*v*g*(3*K.b)-2*g*(6*K.z+3*K.r*K.x-6*K.b-12*K.c+9*K.m)

def S (v g s κ : ℝ) := K.tri_cost v g-2*κ/(1-s)^2*K.bill v g s+κ^2*K.a

theorem tri_eq (v g : ℝ) :
    K.tri_cost v g=K.empty (fun i j k=>(v*K.T i j k-K.L i j k+g*K.G i j k)^2) := by
  unfold tri_cost
  rw [←K.ll,←K.gg,←K.gl,←K.lt,←K.gt,←K.iTT]
  rw [←K.empty_mul,←K.empty_mul,←K.empty_mul,←K.empty_mul,←K.empty_mul]
  rw [←K.empty_add,←K.empty_add,←K.empty_sub,←K.empty_add,←K.empty_sub]
  apply K.same_empty
  intro i j k
  ring

theorem S_nonneg {v g s κ : ℝ}
    (hv : 2 ≤ v) (hg : g ≤ 1/2) (hs : s ≤ 1/2) (hk : 0 ≤ κ) :
    0 ≤ K.S v g s κ := by
  have hc := Paths.correction K.w K.W K.nn K.bounds K.tf hv hg hs hk
  have hh : K.bill v g s =
      (∑ i, K.w i * ∑ j, ν K.w K.W i j * (Paths.p K.w K.W i j - s * Paths.d K.w K.W i)^2 *
        B K.w K.W v g i j) := by
    rw [K.bill_eq]
    unfold gap pair av ν B
    rw [K.d_eq,K.p_eq]
    apply sum_congr rfl
    intro i _
    congr 1
    apply sum_congr rfl
    intro j _
    ring
  have hl : K.tri_cost v g =
      (∑ i, K.w i * ∑ j, ν K.w K.W i j *
        ∑ a, ν K.w K.W i a * (1-K.W j a) * R K.w K.W v g i j a ^ 2) := by
    rw [K.tri_eq]
    unfold empty tr av ν R residual L G
    rw [K.d_eq,K.p_eq,K.T_eq]
    apply sum_congr rfl
    intro i _
    congr 1
    apply sum_congr rfl
    intro j _
    rw [mul_sum,mul_sum]
    apply sum_congr rfl
    intro a _
    ring
  have ha : K.a = ∑ i,K.w i * Paths.d K.w K.W i^4 := rfl
  rw [←hh,←hl,←ha] at hc
  unfold S
  linarith only [hc]

end
end L128.Paths.Kernel
#print axioms L128.Paths.Kernel.tri_eq
#print axioms L128.Paths.Kernel.S_nonneg
