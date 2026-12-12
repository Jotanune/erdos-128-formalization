import Rigidity_KonigDual
open Finset R3Spectral
namespace SparseHalfSuite.Transport
noncomputable section
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

/-- Every optimal cover is saturated by the same optimal real transport.
In particular a vertex carrying less than its prescribed capacity belongs
to the complement of every such cover. -/
theorem tight_cover_saturated {E : I→J→Prop} {a : V I} {b : V J} {u : I×J→ℝ}
    (hu : Subplan E a b u) (L : Finset I) (R : Finset J)
    (cover : ∀ i j,E i j → i∈L ∨ j∈R)
    (tight : (∑ j,incoming u j)=(∑ i∈L,a i)+∑ j∈R,b j) :
    (∀ i∈L,(∑ j,u (i,j))=a i) ∧ (∀ j∈R,incoming u j=b j) := by
  let r (i : I):=∑ j,u (i,j)
  let c:=incoming u
  have actual : Subplan E r c u := ⟨hu.1,fun _=>le_rfl,fun _=>le_rfl,hu.2.2.2⟩
  have cut:=cover_bounds_plan actual L R cover
  have first : (∑ i∈L,r i)≤∑ i∈L,a i := sum_le_sum (fun i _=>hu.2.1 i)
  have last : (∑ j∈R,c j)≤∑ j∈R,b j := sum_le_sum (fun j _=>hu.2.2.1 j)
  have rows : (∑ i∈L,(a i-r i))=0 := by rw [sum_sub_distrib];linarith only [cut,tight,first,last]
  have cols : (∑ j∈R,(b j-c j))=0 := by rw [sum_sub_distrib];linarith only [cut,tight,first,last]
  constructor
  · intro i hi
    exact (sub_eq_zero.mp ((sum_eq_zero_iff_of_nonneg (fun k _=>sub_nonneg.mpr (hu.2.1 k))).mp rows i hi)).symm
  · intro j hj
    exact (sub_eq_zero.mp ((sum_eq_zero_iff_of_nonneg (fun k _=>sub_nonneg.mpr (hu.2.2.1 k))).mp cols j hj)).symm

/-- If every point of the centre sees a maximum independent set in the two
outer shores, an unsaturated outer vertex is adjacent to every centre point. -/
theorem centre_adjacent_of_slack {Z : Type} {E : I→J→Prop} {a : V I} {b : V J} {u : I×J→ℝ}
    (hu : Subplan E a b u) (X : Z→Finset I) (Y : Z→Finset J)
    (anti : ∀ z,∀ i∈X z,∀ j∈Y z,¬E i j)
    (tight : ∀ z,(∑ j,incoming u j)=(∑ i∈(X z)ᶜ,a i)+∑ j∈(Y z)ᶜ,b j) :
    (∀ i,(∑ j,u (i,j))<a i → ∀ z,i∈X z) ∧ (∀ j,incoming u j<b j → ∀ z,j∈Y z) := by
  classical
  have cov (z : Z) (i : I) (j : J) (e : E i j) : i∈(X z)ᶜ ∨ j∈(Y z)ᶜ := by
    by_cases h : i∈X z
    · exact Or.inr (mem_compl.mpr (fun k=>anti z i h j k e))
    · exact Or.inl (mem_compl.mpr h)
  constructor
  · intro i s z
    by_contra miss
    exact (ne_of_lt s) ((tight_cover_saturated hu _ _ (cov z) (tight z)).1 i (mem_compl.mpr miss))
  · intro j s z
    by_contra miss
    exact (ne_of_lt s) ((tight_cover_saturated hu _ _ (cov z) (tight z)).2 j (mem_compl.mpr miss))
end
end SparseHalfSuite.Transport
#print axioms SparseHalfSuite.Transport.tight_cover_saturated
#print axioms SparseHalfSuite.Transport.centre_adjacent_of_slack

