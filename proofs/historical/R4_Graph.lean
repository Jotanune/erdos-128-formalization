import R3_CloneReduction
open Finset
namespace R4Sphere
open R3Spectral
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι]
structure TF (A : M ι) : Prop where
  symmetry : symm A
  entries : ∀ i j, A i j=0 ∨ A i j=1
  diagonal : ∀ i, A i i=0
  triangle : ∀ i j k, A i j*A j k*A k i=0

def mass (p z : V ι) := ∑ i,p i*(z i)^2
def en (A : M ι) (p z : V ι) :=
  form A (fun i=>p i*z i) (fun i=>p i*z i) + ∑ i,p i*row A p i*(z i)^2
/-- Uniform unweighted Q is (diag(deg)+adj)/card. Equivalently the usual
unnormalized quadratic form is bounded by c times the order times the norm. -/
def UnweightedSignlessBound (c : ℝ) : Prop :=
  ∀ (I : Type) [Fintype I] [DecidableEq I] [Nonempty I] (A : M I), TF A →
    ∃ z : V I, 0<(∑ i,(z i)^2) ∧
      form A z z+(∑ i,row A (fun _=>1) i*(z i)^2)≤c*(Fintype.card I)*(∑ i,(z i)^2)

abbrev Copies (p : ι → ℕ) := (i : ι) × Fin (p i)
def blow (A : M ι) (p : ι → ℕ) : M (Copies p) := fun x y=>A x.1 y.1
theorem blowTF {A : M ι} (h : TF A) (p : ι → ℕ) : TF (blow A p) :=
  ⟨fun i j=>h.symmetry i.1 j.1,fun i j=>h.entries i.1 j.1,
   fun i=>h.diagonal i.1,fun i j k=>h.triangle i.1 j.1 k.1⟩
theorem blowDeg (A : M ι) (p : ι → ℕ) (u : Copies p) :
    row (blow A p) (fun _=>1) u=row A (fun i=>(p i:ℝ)) u.1 := by
  classical
  simp [row,blow,Fintype.sum_sigma,mul_comm]
theorem blowForm (A : M ι) (p : ι → ℕ) (z : V (Copies p)) :
    form (blow A p) z z=form A (fun i=>∑ j,z ⟨i,j⟩) (fun i=>∑ j,z ⟨i,j⟩) := by
  unfold form row blow
  simp only [Fintype.sum_sigma,Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_comm]
theorem en_scale (A : M ι) (p x : V ι) (a b : ℝ) :
    en A (fun i=>a*p i) (fun i=>b*x i)=a^2*b^2*en A p x := by
  unfold en form row
  simp only [mul_add,Finset.mul_sum]
  apply congrArg₂ (·+·)
  · apply Finset.sum_congr rfl;intro i _
    apply Finset.sum_congr rfl;intro j _
    ring
  · apply Finset.sum_congr rfl;intro i _
    simp only [Finset.mul_sum,Finset.sum_mul]
    apply Finset.sum_congr rfl;intro j _
    ring
theorem mass_scale (p x : V ι) (a b : ℝ) :
    mass (fun i=>a*p i) (fun i=>b*x i)=a*b^2*mass p x := by
  unfold mass
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl;intro i _
  ring
theorem unitPay (A : M ι) (h : TF A) (p : V ι) (i : ι) :
    en A p (fun j=>if i=j then 1 else 0)=p i*row A p i ∧
    mass p (fun j=>if i=j then 1 else 0)=p i := by
  classical
  simp [en,mass,form,row,mul_ite,ite_mul,h.diagonal]
end
end R4Sphere

#print axioms R4Sphere.blowTF
