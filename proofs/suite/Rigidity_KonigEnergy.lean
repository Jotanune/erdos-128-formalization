import Rigidity_KonigCentre
open Finset R3Spectral
namespace SparseHalfSuite.Transport
noncomputable section
variable {I J Z : Type} [Fintype I] [Fintype J] [Fintype Z]
variable [DecidableEq I] [DecidableEq J]

def oppositeEnergy (E : I→J→Prop) [DecidableRel E] (a : V I) (b : V J) :=
  ∑ i,a i*(∑ j with E i j,b j)

omit [DecidableEq I] [DecidableEq J] in
theorem weighted_columns (E : I→J→Prop) [DecidableRel E] (a : V I) (b : V J) :
    (∑ j,b j*(∑ i with E i j,a i))=oppositeEnergy E a b := by
  classical
  unfold oppositeEnergy
  simp only [sum_filter,mul_sum]
  rw [Finset.sum_comm]
  apply sum_congr rfl;intro i _
  apply sum_congr rfl;intro j _
  by_cases h : E i j <;> simp [h,mul_comm]

/-- Summing the degrees on the two outer shores counts each opposite edge twice.
Every row from the centre sees a maximum independent set in the two shores. -/
theorem opposite_energy_identity (E : I→J→Prop) [DecidableRel E] (a : V I) (b : V J) (c : V Z)
    (X : Z→Finset I) (Y : Z→Finset J) (u : I×J→ℝ)
    (left : ∀ i,(∑ j with E i j,b j)+(∑ z with i∈X z,c z)=∑ z,c z)
    (right : ∀ j,(∑ i with E i j,a i)+(∑ z with j∈Y z,c z)=∑ z,c z)
    (tight : ∀ z,(∑ j,incoming u j)=(∑ i∈(X z)ᶜ,a i)+∑ j∈(Y z)ᶜ,b j) :
    oppositeEnergy E a b=(∑ z,c z)*(∑ j,incoming u j)/2 := by
  classical
  have swap {K : Type} [Fintype K] [DecidableEq K] (w : V K) (S : Z→Finset K) :
      (∑ i,w i*(∑ z with i∈S z,c z))=∑ z,c z*(∑ i∈S z,w i) := by
    have expand (z : Z) : (∑ i∈S z,w i)=∑ i,if i∈S z then w i else 0 := by
      rw [←sum_filter];congr 1;ext k;simp
    simp_rw [expand]
    simp only [sum_filter,mul_sum]
    rw [Finset.sum_comm];apply sum_congr rfl;intro z _
    apply sum_congr rfl;intro i _
    by_cases h : i∈S z <;> simp [h,mul_comm]
  have low : (∑ i,a i*((∑ j with E i j,b j)+(∑ z with i∈X z,c z)))=(∑ i,a i)*(∑ z,c z) := by
    simp only [left,sum_mul]
  have hi : (∑ j,b j*((∑ i with E i j,a i)+(∑ z with j∈Y z,c z)))=(∑ j,b j)*(∑ z,c z) := by
    simp only [right,sum_mul]
  simp only [mul_add,sum_add_distrib,swap] at low hi
  rw [weighted_columns] at hi
  change oppositeEnergy E a b+_= _ at low
  have paid (z : Z) : (∑ i∈X z,a i)+(∑ j∈Y z,b j)=(∑ i,a i)+(∑ j,b j)-(∑ j,incoming u j) := by
    linarith only [tight z,sum_add_sum_compl (X z) a,sum_add_sum_compl (Y z) b]
  have together : (∑ z,c z*(∑ i∈X z,a i))+(∑ z,c z*(∑ j∈Y z,b j))=
      (∑ z,c z)*((∑ i,a i)+(∑ j,b j)-(∑ j,incoming u j)) := by
    rw [←sum_add_distrib];simp only [←mul_add,paid,sum_mul]
  linarith only [low,hi,together,show (∑ z,c z)*((∑ i,a i)+(∑ j,b j)-(∑ j,incoming u j))=
    (∑ i,a i)*(∑ z,c z)+(∑ j,b j)*(∑ z,c z)-(∑ z,c z)*(∑ j,incoming u j) by ring]
end
end SparseHalfSuite.Transport
#print axioms SparseHalfSuite.Transport.weighted_columns
#print axioms SparseHalfSuite.Transport.opposite_energy_identity

