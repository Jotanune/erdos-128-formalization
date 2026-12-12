import Rigidity_KonigEnergy
open Finset R3Spectral
namespace SparseHalfSuite.Transport
noncomputable section
variable {I J Z : Type} [Fintype I] [Fintype J] [Fintype Z]
variable [DecidableEq I] [DecidableEq J]

/-- Every nonisolated outer vertex is saturated. This deduction uses the residual
degree on both outer shores and strictly positive weights at the actual sites. -/
theorem opposite_saturation (E : I→J→Prop) [DecidableRel E] (a : V I) (b : V J) (c : V Z)
    (ap : ∀ i,0<a i) (bp : ∀ j,0<b j) (X : Z→Finset I) (Y : Z→Finset J) (u : I×J→ℝ)
    (plan : Subplan E a b u)
    (slackX : ∀ i,(∑ j,u (i,j))<a i → ∀ z,i∈X z)
    (slackY : ∀ j,incoming u j<b j → ∀ z,j∈Y z)
    (left : ∀ i,(∑ j with E i j,b j)+(∑ z with i∈X z,c z)=∑ z,c z)
    (right : ∀ j,(∑ i with E i j,a i)+(∑ z with j∈Y z,c z)=∑ z,c z) :
    ∀ i j,E i j → (∑ k,u (i,k))=a i ∧ incoming u j=b j := by
  classical
  intro i j edge
  constructor
  · apply le_antisymm (plan.2.1 i)
    by_contra! h
    have old:=left i
    have allz : (univ.filter (fun z=>i∈X z))=univ := by ext z;simp [slackX i h z]
    rw [allz] at old
    have small : b j≤∑ k with E i k,b k := single_le_sum (f:=b) (fun k _=>(bp k).le) (mem_filter.mpr ⟨mem_univ _,edge⟩)
    linarith only [old,small,bp j]
  · apply le_antisymm (plan.2.2.1 j)
    by_contra! h
    have old:=right j
    have allz : (univ.filter (fun z=>j∈Y z))=univ := by ext z;simp [slackY j h z]
    rw [allz] at old
    have small : a i≤∑ k with E k j,a k := single_le_sum (f:=a) (fun k _=>(ap k).le) (mem_filter.mpr ⟨mem_univ _,edge⟩)
    linarith only [old,small,ap i]

omit [DecidableEq I] [DecidableEq J] in
theorem opposite_capacity_square (E : I→J→Prop) [DecidableRel E] (a : V I) (b : V J)
    (u : I×J→ℝ) (plan : Subplan E a b u)
    (saturated : ∀ i j,E i j → (∑ k,u (i,k))=a i ∧ incoming u j=b j) :
    oppositeEnergy E a b≤(∑ j,incoming u j)^2 := by
  classical
  let r (i : I):=∑ k,u (i,k)
  let t:=incoming u
  have rn (i : I) : 0≤r i := sum_nonneg fun k _=>plan.1 _
  have tn (j : J) : 0≤t j := sum_nonneg fun k _=>plan.1 _
  have eq : oppositeEnergy E a b=oppositeEnergy E r t := by
    unfold oppositeEnergy
    simp only [mul_sum];apply sum_congr rfl;intro i _
    apply sum_congr rfl;intro j hj
    obtain ⟨row,col⟩:=saturated i j (mem_filter.mp hj).2
    exact (congrArg₂ (·*·) row col).symm
  have total : (∑ i,r i)=∑ j,t j := Finset.sum_comm
  rw [eq];unfold oppositeEnergy
  calc
    _ ≤ ∑ i,r i*(∑ j,t j) := by
      apply sum_le_sum;intro i _
      exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun j _ _=>tn j)) (rn i)
    _ = _ := by rw [←sum_mul,total];ring
end
end SparseHalfSuite.Transport
#print axioms SparseHalfSuite.Transport.opposite_saturation
#print axioms SparseHalfSuite.Transport.opposite_capacity_square

