import Paths.Pairs

namespace L128.Paths.Kernel
open Finset
noncomputable section
set_option warningAsError true
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
variable {ι : Type*} [Fintype ι] (K : Kernel ι)


theorem P_avg : K.pair K.p=K.x := by simp only [pair,K.avg_p,K.avg_e]
theorem wd2 : K.pair (fun i j=>K.W i j*K.d j)=K.x := by
  rw [K.W_right K.d]
  simp only [x,pow_two]

theorem wdd : K.pair (fun i j=>K.W i j*K.d j*K.d i)=K.z := by
  rw [K.W_d K.d]
  exact K.eq_av fun i=>mul_comm _ _

theorem pd : K.pair (fun i j=>K.p i j*K.d i)=K.z := by
  rw [K.P_left K.d]
  exact K.eq_av fun i=>mul_comm _ _
theorem dp : K.pair (fun i j=>K.p i j*K.d j)=K.z := by
  rw [K.P_right K.d]
  exact K.eq_av fun i=>mul_comm _ _

theorem pd₂ : K.pair (fun i j=>K.p i j*K.d i^2)=K.b := by
  rw [K.P_left (fun i=>K.d i^2)]
  exact K.eq_av fun i=>mul_comm _ _
theorem dp₂ : K.pair (fun i j=>K.p i j*K.d j^2)=K.b := by
  rw [K.P_right (fun i=>K.d i^2)]
  exact K.eq_av fun i=>mul_comm _ _

theorem e0 : K.edge (fun _ _ _=>1)=K.r-2*K.x := by
  rw [K.edge_reduce (fun _ _=>1)]
  simp only [mul_one,K.right K.d,K.wd2,K.P_avg,r]
  ring

theorem ei : K.edge (fun i _ _=>K.d i)=K.r^2-2*K.z := by
  rw [K.edge_reduce (fun i _=>K.d i),K.wdd,K.pd]
  have h : K.pair (fun i j=>K.d j*K.d i)=K.r*K.r := by
    rw [K.swap_pair]
    exact K.prod _ _
  rw [h]
  ring

theorem ej : K.edge (fun _ j _=>K.d j)=K.x-K.y-K.z := by
  rw [K.edge_reduce (fun _ j=>K.d j),K.dp]
  simp only [mul_assoc,←pow_two,K.right,K.W_right]
  unfold x y
  rw [show K.av (fun j=>K.d j*K.d j^2)=K.av (fun j=>K.d j^3) by
       apply K.eq_av;intro j;ring]

theorem ep : K.edge (fun i j _=>K.p i j)=K.z-K.u := by
  rw [K.edge_reduce K.p]
  have h₁ : K.pair (fun i j=>K.d j*K.p i j)=K.z :=
    (K.eq_pair (fun i j=>mul_comm _ _)).trans K.dp
  have h₂ : K.pair (fun i j=>K.W i j*K.d j*K.p i j)=0 := by
    rw [←K.Wp (fun _ j=>K.d j)]
    apply K.eq_pair
    intro i j
    ring
  rw [h₁,h₂,sub_zero]
  simp only [u,pow_two]

theorem eii : K.edge (fun i _ _=>K.d i^2)=K.r*K.x-2*K.b := by
  rw [K.edge_reduce (fun i _=>K.d i^2),K.pd₂,K.W_d (fun i=>K.d i^2)]
  have h₁ : K.pair (fun i j=>K.d j*K.d i^2)=K.r*K.x := by
    rw [K.swap_pair]
    exact K.prod _ _
  have h₂ : K.av (fun i=>K.e i*K.d i^2)=K.b := K.eq_av fun _=>mul_comm _ _
  rw [h₁,h₂]
  ring

theorem eij : K.edge (fun i j _=>K.d i*K.d j)=K.r*K.x-K.b-K.c := by
  rw [K.edge_reduce (fun i j=>K.d i*K.d j)]
  have h₁ : K.pair (fun i j=>K.d j*(K.d i*K.d j))=K.r*K.x := by
    unfold r x
    rw [←K.prod]
    apply K.eq_pair
    intro i j
    ring
  have h₂ : K.pair (fun i j=>K.W i j*K.d j*(K.d i*K.d j))=K.b := by
    rw [K.swap_pair]
    have h : K.av (fun i=>K.e i*K.d i^2)=K.b := K.eq_av fun _=>mul_comm _ _
    rw [←h,←K.W_d (fun i=>K.d i^2)]
    apply K.eq_pair
    intro i j
    dsimp only
    rw [K.sym j i]
    ring
  rw [h₁,h₂]
  simp only [← mul_assoc,K.P_dd]

theorem ejj : K.edge (fun _ j _=>K.d j^2)=K.y-K.a-K.b := by
  rw [K.edge_reduce (fun _ j=>K.d j^2),K.dp₂]
  have h₁ : K.pair (fun _ j=>K.d j*K.d j^2)=K.y := by
    rw [K.right]
    apply K.eq_av
    intro j
    ring
  have h₂ : K.pair (fun i j=>K.W i j*K.d j*K.d j^2)=K.a := by
    simp only [mul_assoc,K.W_right]
    apply K.eq_av
    intro j
    ring
  rw [h₁,h₂]

theorem ejk : K.edge (fun _ j k=>K.d j*K.d k)=K.z-2*K.b := by
  rw [K.ends_reduce (fun j k=>K.d j*K.d k)]
  have h₁ : K.pair (fun i j=>K.W i j*(K.d i*K.d j))=K.z :=
    (K.eq_pair (fun i j=>show K.W i j*(K.d i*K.d j)=K.W i j*K.d j*K.d i by ring)).trans K.wdd
  have h₂ : K.pair (fun i j=>K.W i j*K.d i*(K.d i*K.d j))=K.b := by
    have h : K.av (fun i=>K.e i*K.d i^2)=K.b := K.eq_av fun _=>mul_comm _ _
    rw [←h,←K.W_d (fun i=>K.d i^2)]
    apply K.eq_pair
    intro i j
    ring
  have h₃ : K.pair (fun i j=>K.W i j*K.d j*(K.d i*K.d j))=K.b := by
    rw [K.swap_pair,←h₂]
    apply K.eq_pair
    intro i j
    dsimp only
    rw [K.sym j i]
    ring
  rw [h₁,h₂,h₃]
  ring

end
end L128.Paths.Kernel
#print axioms L128.Paths.Kernel.eii
#print axioms L128.Paths.Kernel.eij
#print axioms L128.Paths.Kernel.ejk
