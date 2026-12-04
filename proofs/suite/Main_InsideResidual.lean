import Main_ReferenceLaw
open Finset R3Spectral
namespace SparseHalfSuite.Cuts
noncomputable section
variable {I : Type} [Fintype I]

def residual (A : M I) (ν d : V I) (r : ℝ) (i : I) := r/2-∑ u,ν u*d u*A i u

/-- Inside the small shore, the common phase imposed by the first mark cancels.
The only uncut edges have both endpoints outside the neighborhood of the second mark. -/
theorem degree_biased_edge (A : M I) (tf : R4Sphere.TF A) (ν d : V I) {r : ℝ} (pos : 0<r)
    (degree : ∑ u,ν u*d u=r) {i j : I} (edge : A i j=1) :
    (∑ u,(ν u*d u/r)*(if A i u=A j u then 1 else 0))=(residual A ν d r i+residual A ν d r j)/r := by
  classical
  have one u : (if A i u=A j u then (1:ℝ) else 0)=1-A i u-A j u := by
    have low := neighbors_disjoint A tf edge u
    rcases tf.entries i u with h|h <;> rcases tf.entries j u with k|k <;> norm_num [h,k] at low ⊢
  simp_rw [one]
  apply (eq_div_iff pos.ne').mpr
  rw [sum_mul]
  have pull u : ν u*d u/r*(1-A i u-A j u)*r=ν u*d u-ν u*d u*A i u-ν u*d u*A j u := by field_simp;ring
  simp_rw [pull];rw [sum_sub_distrib,sum_sub_distrib,degree];dsimp [residual];ring

/-- Averaging the two endpoint residuals of the unoriented edges charges each vertex once by its internal degree. -/
theorem inside_residual_bill (A : M I) (sy : symm A) (X J : V I) (r : ℝ) :
    (∑ i,X i*(∑ j,A i j*X j*((J i+J j)/r)))/2=(∑ i,X i*row A X i*J i)/r := by
  let h i j := X i*(A i j*X j)*J i/r
  have e i j : X i*(A i j*X j*((J i+J j)/r))=h i j+h j i := by dsimp [h];rw [sy j i];ring
  have d i : (∑ j,h i j)=X i*row A X i*J i/r := by
    unfold h row;rw [mul_sum,sum_mul];simp only [div_eq_mul_inv,sum_mul]
  simp_rw [mul_sum,e,sum_add_distrib]
  rw [show (∑ i,∑ j,h j i)=∑ i,∑ j,h i j from sum_comm]
  simp_rw [d];simp only [div_eq_mul_inv,←sum_mul];ring

theorem residual_charge (A : M I) (X J : V I) {m D : ℝ} (x0 : ∀ i,0≤X i)
    (low : ∀ i,0<X i → m≤J i) (cap : ∀ i,0<X i → row A X i≤D) :
    (∑ i,X i*row A X i*J i)≤2*energy A X*m+D*((∑ i,X i*J i)-(∑ i,X i)*m) := by
  have one i : X i*row A X i*J i≤(X i*row A X i)*m+D*(X i*J i-X i*m) := by
    rcases (x0 i).eq_or_lt with z|p
    · simp [←z]
    · have h := mul_nonneg (x0 i) (mul_nonneg (sub_nonneg.mpr (cap i p)) (sub_nonneg.mpr (low i p)))
      linarith only [h]
  have b := sum_le_sum (s:=univ) (fun i _=>one i)
  simp only [sum_add_distrib,←mul_sum,sum_sub_distrib,←sum_mul] at b
  change _≤2*((∑ i,X i*row A X i)/2)*m+_;linarith only [b]
end
end SparseHalfSuite.Cuts
#print axioms SparseHalfSuite.Cuts.degree_biased_edge
#print axioms SparseHalfSuite.Cuts.inside_residual_bill
#print axioms SparseHalfSuite.Cuts.residual_charge
