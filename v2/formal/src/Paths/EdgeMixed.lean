import Paths.Edges

namespace L128.Paths.Kernel
open Finset
noncomputable section
set_option warningAsError true
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
variable {ι : Type*} [Fintype ι] (K : Kernel ι)


theorem mit : K.pair (fun i j=>K.d j*K.p i j^2)=K.m := by
  rw [K.swap_pair]
  apply K.eq_pair
  intro i j
  dsimp only
  rw [K.p_sym]

theorem ep_factor (f : ι → ι → ℝ) :
    K.edge (fun i j _=>f i j*K.p i j)=
    K.pair (fun i j=>K.p i j*f i j*K.d j) -
    K.pair (fun i j=>f i j*K.p i j^2) := by
  rw [K.edge_reduce (fun i j=>f i j*K.p i j)]
  have he : K.pair (fun i j=>K.W i j*K.d j*(f i j*K.p i j))=0 := by
    rw [←K.Wp (fun i j=>K.d j*f i j)]
    apply K.eq_pair
    intro i j
    ring
  rw [he,sub_zero]
  congr 1 <;> apply K.eq_pair <;> intro i j <;> ring

theorem eip : K.edge (fun i j _=>K.d i*K.p i j)=K.c-K.m := by
  rw [K.ep_factor (fun i _=>K.d i),K.P_dd]
  rfl

theorem ejp : K.edge (fun i j _=>K.d j*K.p i j)=K.b-K.m := by
  rw [K.ep_factor (fun _ j=>K.d j),K.mit,←K.dp₂]
  congr 1
  apply K.eq_pair
  intro i j
  ring

theorem epp : K.edge (fun i j _=>K.p i j^2)=K.m-K.w₃ := by
  simp only [pow_two,K.ep_factor K.p]
  rw [←K.mit]
  congr 1
  · apply K.eq_pair
    intro i j
    ring
  · apply K.eq_pair
    intro i j
    ring

theorem epq : K.edge (fun i j k=>K.p i j*K.p i k)=K.pent := by
  apply K.eq_tr
  intro i j k
  dsimp only
  linear_combination
    -K.W j k*K.p i k*(1-K.W i k)*K.p_edge i j -
    K.W j k*K.p i j*K.p_edge i k

theorem a_two (k : ι) :
    K.pair (fun i j=>K.p i j*K.W k i*K.W k j) =
    K.av (fun a=>K.p k a^2) := by
  rw [K.use_p (K.W k) (K.W k)]
  apply K.eq_av
  intro a
  dsimp only
  rw [←pow_two,K.p_sym k a]
  rfl

theorem mark_two :
    K.tr (fun k i j=> K.d k*(K.p i j*K.W k i*K.W k j))=K.m := by
  simp only [tr,K.av_mul]
  unfold m pair
  simp only [K.av_mul]
  apply K.eq_av
  intro k
  dsimp only
  rw [←K.a_two k]
  rfl

theorem ekp : K.edge (fun i j k=>K.d k*K.p i j)=K.c-K.m := by
  have h : K.tr (fun i j k=>K.W j k*K.d k*K.p i j)=K.c := by
    rw [K.cycle]
    simp only [tr,K.av_mul]
    have ha : ∀ j,K.av (fun i=>K.p i j)=K.e j := by
      intro j
      rw [←K.avg_p j]
      exact K.eq_av (fun i=>K.p_sym i j)
    simp only [ha,K.av_mul']
    exact K.eq_av (fun j=>show K.e j*K.e j=K.e j^2 by ring)
  rw [←h,←K.mark_two,K.cycle (fun k i j=>K.d k*(K.p i j*K.W k i*K.W k j)),←K.tr_sub]
  apply K.eq_tr
  intro i j k
  dsimp only
  rw [K.sym k i,K.sym k j]
  linear_combination -(1-K.W i k)*K.W j k*K.d k*K.p_edge i j

end
end L128.Paths.Kernel
#print axioms L128.Paths.Kernel.eip
#print axioms L128.Paths.Kernel.ejp
#print axioms L128.Paths.Kernel.ekp
#print axioms L128.Paths.Kernel.epp
#print axioms L128.Paths.Kernel.epq
