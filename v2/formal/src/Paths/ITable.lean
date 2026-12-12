import Paths.Triple

namespace L128.Paths.Kernel
open Finset
noncomputable section
set_option warningAsError true
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
variable {ι : Type*} [Fintype ι] (K : Kernel ι)


def G (i j k:ι) := K.d i+K.d j+K.d k
def L (i j k:ι) := K.p i j+K.p i k+K.p j k

theorem same_empty {f g : ι → ι → ι → ℝ} (h : ∀ i j k,f i j k=g i j k) :
    K.empty f=K.empty g := congrArg K.empty (funext fun i=>funext fun j=>funext (h i j))

private theorem gg0 : K.empty (fun i _ _=>K.d i*K.d i)=K.x-2*K.y-K.r*K.x+K.a+2*K.b := by
  refine Eq.trans ?_ K.ii
  all_goals
    apply K.same_empty
    intro i j k
    dsimp only
    all_goals ring

private theorem gg1 : K.empty (fun i j _=>K.d i*K.d j)=K.r^2-K.z-2*K.r*K.x+2*K.b+K.c := by
  refine Eq.trans ?_ K.ijk
  all_goals rw [K.flip_empty]
  all_goals rw [K.swap_empty]

private theorem gg2 : K.empty (fun i _ k=>K.d i*K.d k)=K.r^2-K.z-2*K.r*K.x+2*K.b+K.c := by
  refine Eq.trans ?_ K.ijk
  all_goals rw [K.swap_empty]

private theorem gg3 : K.empty (fun i j _=>K.d j*K.d i)=K.r^2-K.z-2*K.r*K.x+2*K.b+K.c := by
  refine Eq.trans ?_ K.ijk
  all_goals rw [K.flip_empty]
  all_goals rw [K.swap_empty]
  all_goals
    apply K.same_empty
    intro i j k
    dsimp only
    all_goals ring

private theorem gg4 : K.empty (fun _ j _=>K.d j*K.d j)=K.x-2*K.y-K.r*K.x+K.a+2*K.b := by
  refine Eq.trans ?_ K.ii
  all_goals rw [K.swap_empty]
  all_goals
    apply K.same_empty
    intro i j k
    dsimp only
    all_goals ring

private theorem gg5 : K.empty (fun _ j k=>K.d j*K.d k)=K.r^2-K.z-2*K.r*K.x+2*K.b+K.c := by
  refine Eq.trans ?_ K.ijk
  all_goals rw [K.flip_empty]

private theorem gg6 : K.empty (fun i _ k=>K.d k*K.d i)=K.r^2-K.z-2*K.r*K.x+2*K.b+K.c := by
  refine Eq.trans ?_ K.ijk
  all_goals rw [K.swap_empty]
  all_goals
    apply K.same_empty
    intro i j k
    dsimp only
    all_goals ring

private theorem gg7 : K.empty (fun _ j k=>K.d k*K.d j)=K.r^2-K.z-2*K.r*K.x+2*K.b+K.c := by
  refine Eq.trans ?_ K.ijk
  all_goals
    apply K.same_empty
    intro i j k
    dsimp only
    all_goals ring

private theorem gg8 : K.empty (fun _ _ k=>K.d k*K.d k)=K.x-2*K.y-K.r*K.x+K.a+2*K.b := by
  refine Eq.trans ?_ K.ii
  all_goals rw [K.flip_empty]
  all_goals rw [K.swap_empty]
  all_goals
    apply K.same_empty
    intro i j k
    dsimp only
    all_goals ring

theorem gg : K.empty (fun i j k=>K.G i j k^2)=
    3*(K.x-2*K.y-K.r*K.x+K.a+2*K.b)+6*(K.r^2-K.z-2*K.r*K.x+2*K.b+K.c) := by
  calc
    _ = K.empty (fun i j k=>
         K.d i*K.d i+
         K.d i*K.d j+
         K.d i*K.d k+
         K.d j*K.d i+
         K.d j*K.d j+
         K.d j*K.d k+
         K.d k*K.d i+
         K.d k*K.d j+
         K.d k*K.d k) := by
      apply K.same_empty
      intro i j k
      dsimp only [G]
      ring
    _ = _ := by
      simp only [K.empty_add,K.gg0,K.gg1,K.gg2,K.gg3,K.gg4,K.gg5,K.gg6,K.gg7,K.gg8]
      ring

private theorem gl0 : K.empty (fun i j _=>K.d i*K.p i j)=K.z-K.b-K.c+K.m := by
  refine Eq.trans ?_ K.iip
  all_goals
    apply K.same_empty
    intro i j k
    dsimp only

private theorem gl1 : K.empty (fun i _ k=>K.d i*K.p i k)=K.z-K.b-K.c+K.m := by
  refine Eq.trans ?_ K.iip
  all_goals rw [K.flip_empty]

private theorem gl2 : K.empty (fun i j k=>K.d i*K.p j k)=K.r*K.x-2*K.c+K.m := by
  refine Eq.trans ?_ K.ikp
  all_goals rw [K.swap_empty]
  all_goals rw [K.flip_empty]

private theorem gl3 : K.empty (fun i j _=>K.d j*K.p i j)=K.z-K.b-K.c+K.m := by
  refine Eq.trans ?_ K.iip
  all_goals rw [K.swap_empty]
  all_goals
    apply K.same_empty
    intro i j k
    dsimp only
    rw [K.p_sym j i]

private theorem gl4 : K.empty (fun i j k=>K.d j*K.p i k)=K.r*K.x-2*K.c+K.m := by
  refine Eq.trans ?_ K.ikp
  all_goals rw [K.flip_empty]

private theorem gl5 : K.empty (fun _ j k=>K.d j*K.p j k)=K.z-K.b-K.c+K.m := by
  refine Eq.trans ?_ K.iip
  all_goals rw [K.swap_empty]
  all_goals rw [K.flip_empty]

private theorem gl6 : K.empty (fun i j k=>K.d k*K.p i j)=K.r*K.x-2*K.c+K.m := by
  refine Eq.trans ?_ K.ikp
  all_goals
    apply K.same_empty
    intro i j k
    dsimp only

private theorem gl7 : K.empty (fun i _ k=>K.d k*K.p i k)=K.z-K.b-K.c+K.m := by
  refine Eq.trans ?_ K.iip
  all_goals rw [K.flip_empty]
  all_goals rw [K.swap_empty]
  all_goals
    apply K.same_empty
    intro i j k
    dsimp only
    rw [K.p_sym j i]

private theorem gl8 : K.empty (fun _ j k=>K.d k*K.p j k)=K.z-K.b-K.c+K.m := by
  refine Eq.trans ?_ K.iip
  all_goals rw [K.flip_empty]
  all_goals rw [K.swap_empty]
  all_goals rw [K.flip_empty]
  all_goals
    apply K.same_empty
    intro i j k
    dsimp only
    rw [K.p_sym j i]

theorem gl : K.empty (fun i j k=>K.G i j k*K.L i j k)=
    6*K.z+3*K.r*K.x-6*K.b-12*K.c+9*K.m := by
  calc
    _ = K.empty (fun i j k=>
         K.d i*K.p i j+
         K.d i*K.p i k+
         K.d i*K.p j k+
         K.d j*K.p i j+
         K.d j*K.p i k+
         K.d j*K.p j k+
         K.d k*K.p i j+
         K.d k*K.p i k+
         K.d k*K.p j k) := by
      apply K.same_empty
      intro i j k
      dsimp only [G,L]
      ring
    _ = _ := by
      simp only [K.empty_add,K.gl0,K.gl1,K.gl2,K.gl3,K.gl4,K.gl5,K.gl6,K.gl7,K.gl8]
      ring

private theorem gt0 : K.empty (fun i j k=>K.d i*K.T i j k)=K.b := by
  refine Eq.trans ?_ K.idT
  all_goals
    apply K.same_empty
    intro i j k
    dsimp only

private theorem gt1 : K.empty (fun i j k=>K.d j*K.T i j k)=K.b := by
  refine Eq.trans ?_ K.idT
  all_goals rw [K.swap_empty]
  all_goals
    apply K.same_empty
    intro i j k
    dsimp only
    rw [K.T_sym]

private theorem gt2 : K.empty (fun i j k=>K.d k*K.T i j k)=K.b := by
  refine Eq.trans ?_ K.idT
  all_goals rw [K.flip_empty]
  all_goals rw [K.swap_empty]
  all_goals
    apply K.same_empty
    intro i j k
    dsimp only
    rw [K.T_right,K.T_sym]

theorem gt : K.empty (fun i j k=>K.G i j k*K.T i j k)=
    3*K.b := by
  calc
    _ = K.empty (fun i j k=>
         K.d i*K.T i j k+
         K.d j*K.T i j k+
         K.d k*K.T i j k) := by
      apply K.same_empty
      intro i j k
      dsimp only [G]
      ring
    _ = _ := by
      simp only [K.empty_add,K.gt0,K.gt1,K.gt2]
      ring

private theorem ll0 : K.empty (fun i j _=>K.p i j*K.p i j)=K.u-2*K.m+K.w₃ := by
  refine Eq.trans ?_ K.ipp
  all_goals
    apply K.same_empty
    intro i j k
    dsimp only
    all_goals ring

private theorem ll1 : K.empty (fun i j k=>K.p i j*K.p i k)=K.c-K.pent := by
  refine Eq.trans ?_ K.ipq
  all_goals
    apply K.same_empty
    intro i j k
    dsimp only

private theorem ll2 : K.empty (fun i j k=>K.p i j*K.p j k)=K.c-K.pent := by
  refine Eq.trans ?_ K.ipq
  all_goals rw [K.swap_empty]
  all_goals
    apply K.same_empty
    intro i j k
    dsimp only
    rw [K.p_sym j i]

private theorem ll3 : K.empty (fun i j k=>K.p i k*K.p i j)=K.c-K.pent := by
  refine Eq.trans ?_ K.ipq
  all_goals rw [K.flip_empty]

private theorem ll4 : K.empty (fun i _ k=>K.p i k*K.p i k)=K.u-2*K.m+K.w₃ := by
  refine Eq.trans ?_ K.ipp
  all_goals rw [K.flip_empty]
  all_goals
    apply K.same_empty
    intro i j k
    dsimp only
    all_goals ring

private theorem ll5 : K.empty (fun i j k=>K.p i k*K.p j k)=K.c-K.pent := by
  refine Eq.trans ?_ K.ipq
  all_goals rw [K.flip_empty]
  all_goals rw [K.swap_empty]
  all_goals
    apply K.same_empty
    intro i j k
    dsimp only
    rw [K.p_sym j i,K.p_sym k i]

private theorem ll6 : K.empty (fun i j k=>K.p j k*K.p i j)=K.c-K.pent := by
  refine Eq.trans ?_ K.ipq
  all_goals rw [K.swap_empty]
  all_goals rw [K.flip_empty]
  all_goals
    apply K.same_empty
    intro i j k
    dsimp only
    rw [K.p_sym k i]

private theorem ll7 : K.empty (fun i j k=>K.p j k*K.p i k)=K.c-K.pent := by
  refine Eq.trans ?_ K.ipq
  all_goals rw [K.flip_empty]
  all_goals rw [K.swap_empty]
  all_goals rw [K.flip_empty]
  all_goals
    apply K.same_empty
    intro i j k
    dsimp only
    rw [K.p_sym j i,K.p_sym k i]

private theorem ll8 : K.empty (fun _ j k=>K.p j k*K.p j k)=K.u-2*K.m+K.w₃ := by
  refine Eq.trans ?_ K.ipp
  all_goals rw [K.swap_empty]
  all_goals rw [K.flip_empty]
  all_goals
    apply K.same_empty
    intro i j k
    dsimp only
    all_goals ring

theorem ll : K.empty (fun i j k=>K.L i j k^2)=
    3*(K.u-2*K.m+K.w₃)+6*(K.c-K.pent) := by
  calc
    _ = K.empty (fun i j k=>
         K.p i j*K.p i j+
         K.p i j*K.p i k+
         K.p i j*K.p j k+
         K.p i k*K.p i j+
         K.p i k*K.p i k+
         K.p i k*K.p j k+
         K.p j k*K.p i j+
         K.p j k*K.p i k+
         K.p j k*K.p j k) := by
      apply K.same_empty
      intro i j k
      dsimp only [L]
      ring
    _ = _ := by
      simp only [K.empty_add,K.ll0,K.ll1,K.ll2,K.ll3,K.ll4,K.ll5,K.ll6,K.ll7,K.ll8]
      ring

private theorem lt0 : K.empty (fun i j k=>K.p i j*K.T i j k)=K.m := by
  refine Eq.trans ?_ K.ipT
  all_goals
    apply K.same_empty
    intro i j k
    dsimp only

private theorem lt1 : K.empty (fun i j k=>K.p i k*K.T i j k)=K.m := by
  refine Eq.trans ?_ K.ipT
  all_goals rw [K.flip_empty]
  all_goals
    apply K.same_empty
    intro i j k
    dsimp only
    rw [K.T_right]

private theorem lt2 : K.empty (fun i j k=>K.p j k*K.T i j k)=K.m := by
  refine Eq.trans ?_ K.ipT
  all_goals rw [K.swap_empty]
  all_goals rw [K.flip_empty]
  all_goals
    apply K.same_empty
    intro i j k
    dsimp only
    rw [K.T_sym,K.T_right]

theorem lt : K.empty (fun i j k=>K.L i j k*K.T i j k)=
    3*K.m := by
  calc
    _ = K.empty (fun i j k=>
         K.p i j*K.T i j k+
         K.p i k*K.T i j k+
         K.p j k*K.T i j k) := by
      apply K.same_empty
      intro i j k
      dsimp only [L]
      ring
    _ = _ := by
      simp only [K.empty_add,K.lt0,K.lt1,K.lt2]
      ring


end
end L128.Paths.Kernel
#print axioms L128.Paths.Kernel.gg
#print axioms L128.Paths.Kernel.gl
#print axioms L128.Paths.Kernel.gt
#print axioms L128.Paths.Kernel.ll
#print axioms L128.Paths.Kernel.lt
