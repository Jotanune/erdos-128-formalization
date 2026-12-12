import Main_SiteMoments
open Finset R3Spectral
namespace SparseHalfSuite.Deletion
open Cuts
noncomputable section
variable {I : Type} [Fintype I]

theorem edge_mass (A : M I) (tf : R4Sphere.TF A) (w : V I) (w0 : ∀ i,0≤w i)
    {i j : I} (edge : A i j=1) : row A w i+row A w j≤∑ v,w v := by
  have b := sum_le_sum (s:=univ) (fun v _=>mul_le_mul_of_nonneg_right (neighbors_disjoint A tf edge v) (w0 v))
  simpa only [add_mul,sum_add_distrib,one_mul,row] using b

theorem nonnegative_degree (A : M I) (tf : R4Sphere.TF A) (w : V I) (w0 : ∀ i,0≤w i) (i : I) :
    0≤row A w i ∧ row A w i≤∑ v,w v := by
  have box j : 0≤A i j*w j ∧ A i j*w j≤w j := by
    rcases tf.entries i j with h|h <;> simp [h,w0 j]
  exact ⟨sum_nonneg (fun j _=>(box j).1),sum_le_sum (fun j _=>(box j).2)⟩

theorem mantel_weighted (A : M I) (tf : R4Sphere.TF A) (w : V I) (w0 : ∀ i,0≤w i) :
    4*energy A w≤(∑ i,w i)^2 := by
  let d := row A w
  let h := ∑ i,w i
  let m := ∑ i,w i*d i
  let s := ∑ i,w i*d i*d i
  have term i j : A i j*w j*(d i+d j)≤A i j*w j*h := by
    rcases tf.entries i j with z|one
    · simp [z]
    · simp only [one,one_mul];exact mul_le_mul_of_nonneg_left (edge_mass A tf w w0 one) (w0 j)
  have bound i := sum_le_sum (s:=univ) (fun j _=>term i j)
  have localBound i : d i*d i+neighborField A w d i≤d i*h := by
    have eq j : A i j*w j*(d i+d j)=A i j*w j*d i+neighborMass A w i j*d j := by unfold neighborMass;ring
    have b := bound i
    simp_rw [eq] at b
    simpa only [sum_add_distrib,←sum_mul] using b
  have total := sum_le_sum (s:=univ) (fun i _=>mul_le_mul_of_nonneg_left (localBound i) (w0 i))
  have right i : w i*(d i*h)=w i*d i*h := by ring
  have left i : w i*(d i*d i)=w i*d i*d i := by ring
  simp only [mul_add,left,right,sum_add_distrib,neighbor_expectation A tf.symmetry,←sum_mul] at total
  change s+s≤m*h at total
  have cs := sum_nonneg (s:=univ) (fun i _=>mul_nonneg (w0 i) (sq_nonneg (h*d i-m)))
  have expand i : w i*(h*d i-m)^2=h^2*(w i*d i*d i)-(2*h*m)*(w i*d i)+m^2*w i := by ring
  simp only [expand,sum_add_distrib,sum_sub_distrib,←mul_sum] at cs
  change 0≤h^2*s-2*h*m*m+m^2*h at cs
  have hp : 0≤h := sum_nonneg (fun i _=>w0 i)
  have mp : 0≤m := sum_nonneg (fun i _=>mul_nonneg (w0 i) (nonnegative_degree A tf w w0 i).1)
  have upper := mul_le_mul_of_nonneg_left total (sq_nonneg h)
  change 4*(m/2)≤h^2
  by_contra! violation
  have mpos : 0<m := by nlinarith only [violation,sq_nonneg h]
  have hpos : 0<h := by
    rcases hp.eq_or_lt with z|pos
    · have all0 : ∀ i,w i=0 := fun i=>le_antisymm ((single_le_sum (fun j _=>w0 j) (mem_univ i)).trans_eq z.symm) (w0 i)
      have mz : m=0 := by simp [m,all0]
      linarith
    · exact pos
  have strict := mul_pos (mul_pos hpos mpos) (show 0<2*m-h^2 by linarith only [violation])
  nlinarith only [cs,upper,strict]
end
end SparseHalfSuite.Deletion
#print axioms SparseHalfSuite.Deletion.edge_mass
#print axioms SparseHalfSuite.Deletion.nonnegative_degree
#print axioms SparseHalfSuite.Deletion.mantel_weighted
