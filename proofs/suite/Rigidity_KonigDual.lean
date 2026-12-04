import Rigidity_KonigLift
open Finset R3Spectral
namespace SparseHalfSuite.Transport
noncomputable section
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

def Subplan (E : I→J→Prop) (a : V I) (b : V J) (u : I×J→ℝ) :=
  (∀ z,0≤u z) ∧ (∀ i,(∑ j,u (i,j))≤a i) ∧ (∀ j,incoming u j≤b j) ∧
  ∀ i j,¬E i j → u (i,j)=0

theorem cover_bounds_plan {E : I→J→Prop} {a : V I} {b : V J} {u : I×J→ℝ}
    (hu : Subplan E a b u) (L : Finset I) (R : Finset J)
    (cover : ∀ i j,E i j → i∈L ∨ j∈R) :
    (∑ j,incoming u j)≤(∑ i∈L,a i)+∑ j∈R,b j := by
  classical
  have rest (i : I) (hi : i∉L) : (∑ j∈Rᶜ,u (i,j))=0 := by
    apply sum_eq_zero
    intro j hj;apply hu.2.2.2 i j
    intro edge;exact (cover i j edge).elim hi (mem_compl.mp hj)
  have cut : (∑ j∈Rᶜ,incoming u j)≤∑ i∈L,a i := by
    unfold incoming
    rw [Finset.sum_comm,←sum_add_sum_compl L]
    have zero : (∑ i∈Lᶜ,∑ j∈Rᶜ,u (i,j))=0 :=
      sum_eq_zero (fun i hi=>rest i (mem_compl.mp hi))
    rw [zero,add_zero]
    apply sum_le_sum;intro i _
    exact (sum_le_sum_of_subset_of_nonneg (subset_univ Rᶜ) (fun j _ _=>hu.1 _)).trans (hu.2.1 i)
  have demand : (∑ j∈R,incoming u j)≤∑ j∈R,b j := sum_le_sum (fun j _=>hu.2.2.1 j)
  linarith only [cut,demand,sum_add_sum_compl R (incoming u)]

/-- A single fractional matching on the actual edges attains the weight of an actual
vertex cover. The masses may be arbitrary nonnegative real numbers on the two shores. -/
theorem weighted_konig (E : I→J→Prop) [DecidableRel E] (a : V I) (b : V J)
    (an : ∀ i,0≤a i) (bn : ∀ j,0≤b j) :
    ∃ (L : Finset I) (R : Finset J) (u : I×J→ℝ), (∀ i j,E i j → i∈L ∨ j∈R) ∧
      Subplan E a b u ∧ (∑ j,incoming u j)=(∑ i∈L,a i)+∑ j∈R,b j := by
  classical
  let d (S : Finset J):=(∑ j∈S,b j)-∑ i∈suppliers E S,a i
  obtain ⟨S,_,best⟩:=exists_max_image univ d ⟨∅,mem_univ _⟩
  have dn : 0≤d S := by simpa [d,suppliers] using best ∅ (mem_univ _)
  obtain ⟨u,n,row,col,zero,gt⟩:=deficit_transport E a b an bn (d S) dn (fun T=>best T (mem_univ _))
  have cu : ∀ i j,E i j → i∈suppliers E S ∨ j∈Sᶜ := by
    intro i j edge
    by_cases mem : j∈S
    · exact Or.inl (mem_filter.mpr ⟨mem_univ _,j,mem,edge⟩)
    · exact Or.inr (mem_compl.mpr mem)
  have hu : Subplan E a b u := ⟨n,row,col,zero⟩
  refine ⟨suppliers E S,Sᶜ,u,cu,hu,le_antisymm (cover_bounds_plan hu _ _ cu) ?_⟩
  dsimp [d] at gt
  linarith only [gt,sum_add_sum_compl S b]
end
end SparseHalfSuite.Transport
#print axioms SparseHalfSuite.Transport.cover_bounds_plan
#print axioms SparseHalfSuite.Transport.weighted_konig

