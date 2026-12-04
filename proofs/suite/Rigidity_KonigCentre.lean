import Rigidity_KonigSaturation
open Finset R3Spectral
namespace SparseHalfSuite.Transport
noncomputable section
variable {I J Z : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

/-- Every maximum independent pair in a bipartite graph has weight equal to
total capacity minus the cost of one fixed minimum cover. -/
theorem maximum_neighbour_transport (E : I→J→Prop) [DecidableRel E] (a : V I) (b : V J)
    (an : ∀ i,0≤a i) (bn : ∀ j,0≤b j) (X : Z→Finset I) (Y : Z→Finset J)
    (anti : ∀ z,∀ i∈X z,∀ j∈Y z,¬E i j)
    (maximal : ∀ z (U : Finset I) (V : Finset J),(∀ i∈U,∀ j∈V,¬E i j) →
      (∑ i∈U,a i)+(∑ j∈V,b j)≤(∑ i∈X z,a i)+∑ j∈Y z,b j) :
    ∃ u : I×J→ℝ, Subplan E a b u ∧
      (∀ z,(∑ j,incoming u j)=(∑ i∈(X z)ᶜ,a i)+∑ j∈(Y z)ᶜ,b j) ∧
      (∀ i,(∑ j,u (i,j))<a i → ∀ z,i∈X z) ∧ (∀ j,incoming u j<b j → ∀ z,j∈Y z) := by
  classical
  obtain ⟨L,R,u,cover,plan,tight⟩:=weighted_konig E a b an bn
  have other : ∀ i∈Lᶜ,∀ j∈Rᶜ,¬E i j := by
    intro i hi j hj e;exact (cover i j e).elim (mem_compl.mp hi) (mem_compl.mp hj)
  have attained (z : Z) : (∑ j,incoming u j)=(∑ i∈(X z)ᶜ,a i)+∑ j∈(Y z)ᶜ,b j := by
    apply le_antisymm
    · apply cover_bounds_plan plan
      intro i j e
      by_cases inside : i∈X z
      · exact Or.inr (mem_compl.mpr (fun k=>anti z i inside j k e))
      · exact Or.inl (mem_compl.mpr inside)
    · linarith only [maximal z Lᶜ Rᶜ other,tight,sum_add_sum_compl L a,sum_add_sum_compl R b,
        sum_add_sum_compl (X z) a,sum_add_sum_compl (Y z) b]
  exact ⟨u,plan,attained,centre_adjacent_of_slack plan X Y anti attained⟩

/-- A replacement by a larger independent set in a disjoint anticomplete
block would enlarge the maximum independent neighbourhood in the whole graph. -/
theorem replace_neighbourhood {K : Type} [Fintype K] [DecidableEq K] (E : K→K→Prop) (sy : Symmetric E)
    (w : V K) (N H : Finset K)
    (ind : ∀ x∈N,∀ y∈N,¬E x y) (maximal : ∀ S : Finset K,(∀ x∈S,∀ y∈S,¬E x y) → (∑ x∈S,w x)≤∑ x∈N,w x)
    (outside : ∀ x∈N\H,∀ y∈H,¬E x y)
    (S : Finset K) (sub : S⊆H) (anti : ∀ x∈S,∀ y∈S,¬E x y) :
    (∑ x∈S,w x)≤∑ x∈N∩H,w x := by
  classical
  have ext : Disjoint (N\H) S := disjoint_left.mpr (fun x hx hs=>(mem_sdiff.mp hx).2 (sub hs))
  have ok : ∀ x∈(N\H)∪S,∀ y∈(N\H)∪S,¬E x y := by
    intro x hx y hy
    rcases mem_union.mp hx with a|a <;> rcases mem_union.mp hy with b|b
    · exact ind x (mem_sdiff.mp a).1 y (mem_sdiff.mp b).1
    · exact outside x a y (sub b)
    · exact fun h=>outside y b x (sub a) (sy h)
    · exact anti x a y b
  have eq : Disjoint (N\H) (N∩H) := disjoint_left.mpr (fun x hx hh=>(mem_sdiff.mp hx).2 (mem_inter.mp hh).2)
  have whole : (N\H)∪(N∩H)=N := by ext x;simp only [mem_union,mem_sdiff,mem_inter];tauto
  have value:=sum_union (f:=w) eq
  rw [whole] at value
  have bound:=maximal _ ok
  rw [sum_union ext] at bound
  linarith only [value,bound]
end
end SparseHalfSuite.Transport
#print axioms SparseHalfSuite.Transport.maximum_neighbour_transport
#print axioms SparseHalfSuite.Transport.replace_neighbourhood

