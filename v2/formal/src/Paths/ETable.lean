import Paths.ITable

namespace L128.Paths.Kernel
open Finset
noncomputable section
set_option warningAsError true
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
variable {ι : Type*} [Fintype ι] (K : Kernel ι)


def D (j k:ι) := (K.d j + K.d k)/2
def P (i j k:ι) := (K.p i j + K.p i k)/2

theorem same_edge {f g : ι → ι → ι → ℝ} (h : ∀ i j k,f i j k=g i j k) :
    K.edge f=K.edge g := congrArg K.edge (funext fun i=>funext fun j=>funext (h i j))

theorem ek : K.edge (fun _ _ k=>K.d k)=K.x-K.y-K.z := by rw [K.flip_edge,K.ej]
theorem eqp : K.edge (fun i _ k=>K.p i k)=K.z-K.u := by rw [K.flip_edge,K.ep]
theorem eik : K.edge (fun i _ k=>K.d i*K.d k)=K.r*K.x-K.b-K.c := by rw [K.flip_edge,K.eij]
theorem eiq : K.edge (fun i _ k=>K.d i*K.p i k)=K.c-K.m := by rw [K.flip_edge,K.eip]
theorem ekk : K.edge (fun _ _ k=>K.d k^2)=K.y-K.a-K.b := by rw [K.flip_edge,K.ejj]
theorem eqq : K.edge (fun i _ k=>K.p i k^2)=K.m-K.w₃ := by rw [K.flip_edge,K.epp]
theorem ekq : K.edge (fun i _ k=>K.d k*K.p i k)=K.b-K.m := by rw [K.flip_edge,K.ejp]
theorem ejq : K.edge (fun i j k=>K.d j*K.p i k)=K.c-K.m := by rw [K.flip_edge,K.ekp]

theorem ed : K.edge (fun _ j k=>K.D j k)=K.x-K.y-K.z := by
  calc
    _ = K.edge (fun _ j k=>1/2*(K.d j+K.d k)) := by
      apply K.same_edge
      intro i j k
      dsimp only [D,P]
      ring
    _ = _ := by
      simp only [K.edge_add,K.edge_sub,K.edge_mul,K.ej,K.ek]
      ring

theorem er : K.edge (fun i j k=>K.P i j k)=K.z-K.u := by
  calc
    _ = K.edge (fun i j k=>1/2*(K.p i j+K.p i k)) := by
      apply K.same_edge
      intro i j k
      dsimp only [D,P]
      ring
    _ = _ := by
      simp only [K.edge_add,K.edge_sub,K.edge_mul,K.ep,K.eqp]
      ring

theorem eid : K.edge (fun i j k=>K.d i*K.D j k)=K.r*K.x-K.b-K.c := by
  calc
    _ = K.edge (fun i j k=>1/2*(K.d i*K.d j+K.d i*K.d k)) := by
      apply K.same_edge
      intro i j k
      dsimp only [D,P]
      ring
    _ = _ := by
      simp only [K.edge_add,K.edge_sub,K.edge_mul,K.eij,K.eik]
      ring

theorem eir : K.edge (fun i j k=>K.d i*K.P i j k)=K.c-K.m := by
  calc
    _ = K.edge (fun i j k=>1/2*(K.d i*K.p i j+K.d i*K.p i k)) := by
      apply K.same_edge
      intro i j k
      dsimp only [D,P]
      ring
    _ = _ := by
      simp only [K.edge_add,K.edge_sub,K.edge_mul,K.eip,K.eiq]
      ring

theorem edd : K.edge (fun _ j k=>K.D j k^2)=(K.y+K.z-K.a-3*K.b)/2 := by
  calc
    _ = K.edge (fun _ j k=>1/4*(K.d j^2+K.d k^2+2*(K.d j*K.d k))) := by
      apply K.same_edge
      intro i j k
      dsimp only [D,P]
      ring
    _ = _ := by
      simp only [K.edge_add,K.edge_sub,K.edge_mul,K.ejj,K.ekk,K.ejk]
      ring

theorem edp : K.edge (fun i j k=>K.D j k*K.P i j k)=(K.b+K.c-2*K.m)/2 := by
  calc
    _ = K.edge (fun i j k=>1/4*((K.d j*K.p i j+K.d k*K.p i k)+(K.d j*K.p i k+K.d k*K.p i j))) := by
      apply K.same_edge
      intro i j k
      dsimp only [D,P]
      ring
    _ = _ := by
      simp only [K.edge_add,K.edge_sub,K.edge_mul,K.ejp,K.ekq,K.ejq,K.ekp]
      ring

theorem err : K.edge (fun i j k=>K.P i j k^2)=(K.m-K.w₃+K.pent)/2 := by
  calc
    _ = K.edge (fun i j k=>1/4*(K.p i j^2+K.p i k^2+2*(K.p i j*K.p i k))) := by
      apply K.same_edge
      intro i j k
      dsimp only [D,P]
      ring
    _ = _ := by
      simp only [K.edge_add,K.edge_sub,K.edge_mul,K.epp,K.eqq,K.epq]
      ring

theorem addiff : K.edge (fun _ j k=>(K.d j-K.d k)^2)=2*(K.y-K.z-K.a+K.b) := by
  calc
    _ = K.edge (fun _ j k=>K.d j^2+K.d k^2-2*(K.d j*K.d k)) := by
      apply K.same_edge
      intro i j k
      dsimp only [D,P]
      ring
    _ = _ := by
      simp only [K.edge_add,K.edge_sub,K.edge_mul,K.ejj,K.ekk,K.ejk]
      ring

theorem mixdiff : K.edge (fun i j k=>(K.d j-K.d k)*(K.p i j-K.p i k))=2*(K.b-K.c) := by
  calc
    _ = K.edge (fun i j k=>(K.d j*K.p i j+K.d k*K.p i k)-(K.d j*K.p i k+K.d k*K.p i j)) := by
      apply K.same_edge
      intro i j k
      dsimp only [D,P]
      ring
    _ = _ := by
      simp only [K.edge_add,K.edge_sub,K.edge_mul,K.ejp,K.ekq,K.ejq,K.ekp]
      ring

theorem ppdiff : K.edge (fun i j k=>(K.p i j-K.p i k)^2)=2*(K.m-K.w₃-K.pent) := by
  calc
    _ = K.edge (fun i j k=>K.p i j^2+K.p i k^2-2*(K.p i j*K.p i k)) := by
      apply K.same_edge
      intro i j k
      dsimp only [D,P]
      ring
    _ = _ := by
      simp only [K.edge_add,K.edge_sub,K.edge_mul,K.epp,K.eqq,K.epq]
      ring

end
end L128.Paths.Kernel
#print axioms L128.Paths.Kernel.ed
#print axioms L128.Paths.Kernel.er
#print axioms L128.Paths.Kernel.eid
#print axioms L128.Paths.Kernel.eir
#print axioms L128.Paths.Kernel.edd
#print axioms L128.Paths.Kernel.edp
#print axioms L128.Paths.Kernel.err
#print axioms L128.Paths.Kernel.addiff
#print axioms L128.Paths.Kernel.mixdiff
#print axioms L128.Paths.Kernel.ppdiff
