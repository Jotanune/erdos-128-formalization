import Inertia_StrictHall
open Finset R3Spectral
namespace SparseHalfSuite.Minimum
open PathStructure DegreeReduction
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I] {E : I→I→Prop} [DecidableRel E]

/-- Every subset satisfies the weighted Hall inequalities on the graph of a
minimum-order counterexample, including subsets which contain internal edges. -/
theorem weighted_hall (sy : Symmetric E) (ir : Irreflexive E) (tf : TriangleFree E)
    (minOrder : MinimalOrder (Fintype.card I)) {w : V I} (hw : capacities w) (positive : ∀ i,0<w i)
    (bad : 1/50<beta (matrixOf E) w) (S : Finset I) : value w S≤value w (neighbours E S) := by
  classical
  let N:=neighbours E S
  let T:=S\N
  have stable : Independent E T := by
    intro i hi j hj edge
    exact (mem_sdiff.mp hj).2 (mem_filter.mpr ⟨mem_univ _,i,(mem_sdiff.mp hi).1,edge⟩)
  have incl : neighbours E T⊆N\S := by
    intro j hj
    obtain ⟨i,hi,edge⟩:=(mem_filter.mp hj).2
    refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,i,(mem_sdiff.mp hi).1,edge⟩,?_⟩
    intro inS;exact (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨mem_univ _,j,inS,sy edge⟩)
  have monotone {U V : Finset I} (h : U⊆V) : value w U≤value w V :=
    sum_le_sum_of_subset_of_nonneg h (fun i _ _=>hw.1 i)
  by_cases ne : T.Nonempty
  · have cut:=(strict_hall sy ir tf minOrder hw positive bad T ne stable).le.trans (monotone incl)
    have spl (U V : Finset I) : value w (U\V)+value w (U∩V)=value w U := by
      unfold value;rw [←sum_union (by exact Finset.disjoint_left.mpr fun i h k=>(mem_sdiff.mp h).2 (mem_inter.mp k).2)]
      congr 1;ext i;by_cases hi : i∈V <;> simp [hi]
    have left:=spl S N;have right:=spl N S;rw [inter_comm N S] at right
    change value w (S\N)≤value w (N\S) at cut
    change value w S≤value w N;linarith
  · apply monotone
    intro i hi;by_contra missed
    exact ne ⟨i,mem_sdiff.mpr ⟨hi,missed⟩⟩
end
end SparseHalfSuite.Minimum
#print axioms SparseHalfSuite.Minimum.weighted_hall

