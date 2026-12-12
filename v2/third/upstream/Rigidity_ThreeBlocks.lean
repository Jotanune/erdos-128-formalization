import Rigidity_ModelRows
import Rigidity_ErrorBudget
open Finset R3Spectral
namespace SparseHalfSuite.Deletion
noncomputable section
variable {I : Type} [Fintype I]

theorem block_energy (K : M I) (sy : symm K) (w u v l : V I) (split : ∀ i,w i=u i+v i+l i) :
    energy K w=energy K u+energy K v+energy K l+form K v u+form K l u+form K v l := by
  classical
  let z := fun i=>u i+v i
  have one := R4Rounding.splitCost K sy u v 1 1
  have two := R4Rounding.splitCost K sy z l 1 1
  have cross := form_add_left K u v l 1 1
  simp only [one_mul,one_pow,mul_one] at one two cross
  change energy K z=_ at one
  change energy K (fun i=>z i+l i)=_ at two
  change form K z l=_ at cross
  rw [funext split,form_symm sy v u,form_symm sy l u]
  linarith only [one,two,cross]

theorem nonnegative_form (K : M I) (nn : ∀ i j,0≤K i j) (u v : V I)
    (u0 : ∀ i,0≤u i) (v0 : ∀ i,0≤v i) : 0≤form K u v :=
  sum_nonneg fun i _=>mul_nonneg (u0 i) (sum_nonneg fun j _=>mul_nonneg (nn i j) (v0 j))

theorem zero_block (K : M I) (w : V I) (zero : ∀ i j,w i≠0 → w j≠0 → K i j=0) :
    energy K w=0 := by
  have eq i : w i*(∑ j,K i j*w j)=0 := by
    by_cases h : w i=0
    · simp [h]
    · have inner j : K i j*w j=0 := by by_cases v : w j=0 <;> simp [v,zero i j h]
      simp [inner]
  simp [energy,R4Rounding.cost,form,row,eq]

theorem defect_budget (A : M I) (tf : R4Sphere.TF A) (c : I→Fin 5)
    (w u v l : V I) (split : ∀ i,w i=u i+v i+l i)
    (u0 : ∀ i,0≤u i) (v0 : ∀ i,0≤v i) (l0 : ∀ i,0≤l i) {s t : ℝ} (smin : 29/150≤s)
    (small : (∑ i,v i)+(∑ i,l i)≤1/150)
    (core : ∀ i j,u i≠0 → u j≠0 → added A c i j=0)
    (high : ∀ i j,v i≠0 → v j≠0 → added A c i j=0)
    (trace : 5*t^2≤energy (absent A c) u)
    (costH : ∀ i,v i≠0 → row (added A c) u i≤2*energy (absent A c) u/s)
    (costL : ∀ i,l i≠0 → row (added A c) u i≤3*t)
    (lack : ∀ i,l i≠0 → s/2≤row (absent A c) u i) :
    energy (added A c) w≤13/70*energy (absent A c) w := by
  obtain ⟨sk,se,kn,en⟩ := defect_properties A tf c
  let K := absent A c
  let B := added A c
  let Vh := ∑ i,v i
  let Vl := ∑ i,l i
  let H := energy K u
  have V0 : 0≤Vh := sum_nonneg fun i _=>v0 i
  have L0 : 0≤Vl := sum_nonneg fun i _=>l0 i
  have H0 : 0≤H := div_nonneg (nonnegative_form K kn u u u0 u0) (by norm_num)
  have payH : form B v u≤Vh*(2*H/s) := by
    dsimp [form,Vh];rw [sum_mul];apply sum_le_sum;intro i _
    by_cases z : v i=0
    · simp [z]
    · exact mul_le_mul_of_nonneg_left (costH i z) (v0 i)
  have payL : form B l u≤Vl*(3*t) := by
    dsimp [form,Vl];rw [sum_mul];apply sum_le_sum;intro i _
    by_cases z : l i=0
    · simp [z]
    · exact mul_le_mul_of_nonneg_left (costL i z) (l0 i)
  have missing : Vl*(s/2)≤form K l u := by
    dsimp [form,Vl];rw [sum_mul];apply sum_le_sum;intro i _
    by_cases z : l i=0
    · simp [z]
    · exact mul_le_mul_of_nonneg_left (lack i z) (l0 i)
  have monotone : energy B l≤energy A l := by
    apply div_le_div_of_nonneg_right _ (by norm_num)
    exact sum_le_sum fun i _=>mul_le_mul_of_nonneg_left (sum_le_sum fun j _=>
      mul_le_mul_of_nonneg_right (en i j).2 (l0 j)) (l0 i)
  have edge i j : B i j≤1 := (en i j).2.trans (by rcases tf.entries i j with h|h <;> simp [h])
  have cross := form_bound edge v0 l0
  have Ksplit := block_energy K sk w u v l split
  have Esplit := block_energy B se w u v l split
  rw [zero_block B u core,zero_block B v high] at Esplit
  apply error_budget (h:=Vh+Vl) (l:=Vl) (s:=s) (H:=H) (t:=t) L0 (by linarith) small smin H0 trace
  · have nv : 0≤energy K v := div_nonneg (nonnegative_form K kn v v v0 v0) (by norm_num)
    have nl : 0≤energy K l := div_nonneg (nonnegative_form K kn l l l0 l0) (by norm_num)
    nlinarith only [Ksplit,nv,nl,missing,nonnegative_form K kn v u v0 u0,nonnegative_form K kn v l v0 l0]
  · have man := mantel_weighted A tf l l0
    change 4*energy A l≤Vl^2 at man
    change form B v l≤Vh*Vl at cross
    have scalar : Vh*(2*H/s)=2*(Vh+Vl-Vl)*H/s := by ring
    nlinarith only [Esplit,cross,monotone,man,payH,payL,scalar]

end
end SparseHalfSuite.Deletion
#print axioms SparseHalfSuite.Deletion.block_energy
#print axioms SparseHalfSuite.Deletion.nonnegative_form
#print axioms SparseHalfSuite.Deletion.zero_block
#print axioms SparseHalfSuite.Deletion.defect_budget
