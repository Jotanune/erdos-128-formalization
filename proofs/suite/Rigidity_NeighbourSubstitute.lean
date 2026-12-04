import Rigidity_OccurrenceClass
open Finset R3Spectral
namespace SparseHalfSuite.Graphon
open Minimum PathStructure DegreeReduction
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]

/-- In a graph whose neighbourhoods attain the independence bound, a piece
of a neighbourhood is maximum on any set anticomplete to its remaining part. -/
theorem neighbour_substitute {E : I→I→Prop} [DecidableRel E] (sy : Symmetric E) (tf : TriangleFree E)
    (w : V I) {d : ℝ} (high : ∀ U : Finset I,Independent E U → value w U≤d)
    (x : I) (full : row (matrixOf E) w x=d) (T U : Finset I) (sub : U⊆T) (ind : Independent E U)
    (separate : ∀ i∈T,∀ j,E x j → j∉T → ¬E i j) :
    value w U≤value w ((univ.filter (E x))∩T) := by
  let N:=univ.filter (E x)
  have size : value w N=d := by simpa [N,value,row,matrixOf,Finset.sum_filter] using full
  have avoid : Disjoint U (N \ T) := by
    apply Finset.disjoint_left.mpr;intro j ju jo;exact (mem_sdiff.mp jo).2 (sub ju)
  have clean : Independent E (U∪(N \ T)) := by
    intro i hi j hj edge
    rcases mem_union.mp hi with a|a <;> rcases mem_union.mp hj with b|b
    · exact ind i a j b edge
    · exact separate i (sub a) j (mem_filter.mp (mem_sdiff.mp b).1).2 (mem_sdiff.mp b).2 edge
    · exact separate j (sub b) i (mem_filter.mp (mem_sdiff.mp a).1).2 (mem_sdiff.mp a).2 (sy edge)
    · exact tf x i j (mem_filter.mp (mem_sdiff.mp a).1).2 edge (sy (mem_filter.mp (mem_sdiff.mp b).1).2)
  have bound:=high _ clean
  change (∑ i∈U∪(N \ T),w i)≤d at bound
  rw [sum_union avoid] at bound
  have dis : Disjoint (N∩T) (N \ T) := by
    apply Finset.disjoint_left.mpr;intro j ha hb;exact (mem_sdiff.mp hb).2 (mem_inter.mp ha).2
  have cover : (N∩T)∪(N \ T)=N := by ext j;by_cases hj:j∈T <;> simp [hj]
  have account:=sum_union (f:=w) dis
  rw [cover] at account
  change (∑ i∈N,w i)=d at size
  change (∑ i∈U,w i)≤∑ i∈N∩T,w i
  linarith only [size,account,bound]
end
end SparseHalfSuite.Graphon
#print axioms SparseHalfSuite.Graphon.neighbour_substitute

