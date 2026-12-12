import Main_RegionalTraces
import Main_CutMoments
open Finset R3Spectral
namespace SparseHalfSuite.TraceCut
open Cuts Minimum PathStructure DegreeReduction FiniteRows
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I] {E : I→I→Prop} [DecidableRel E]

theorem row_on_set (w : V I) (S : Finset I) (i : I) :
    row (matrixOf E) (shore w S) i=value w (traceRow E S i) := by
  unfold row matrixOf shore value traceRow
  rw [sum_filter]
  calc
    _ = ∑ j, if j∈S then (if E i j then w j else 0) else 0 := by
      apply sum_congr rfl;intro j _
      by_cases a : j∈S <;> by_cases b : E i j <;> simp [a,b]
    _ = _ := by simp

theorem cross_on_sets (w : V I) (S T : Finset I) :
    form (matrixOf E) (shore w S) (shore w T)=∑ i∈S,w i*value w (traceRow E T i) := by
  unfold form;simp_rw [row_on_set]
  calc
    _ = ∑ i, if i∈S then w i*value w (traceRow E T i) else 0 := by
      apply sum_congr rfl;intro i _
      by_cases h : i∈S <;> simp [shore,h]
    _ = _ := by simp

theorem independent_zero (w : V I) {S : Finset I} (ind : Independent E S) :
    energy (matrixOf E) (shore w S)=0 := by
  unfold energy R4Rounding.cost
  rw [cross_on_sets]
  have z (i : I) (hi : i∈S) : traceRow E S i=∅ := by
    apply eq_empty_iff_forall_notMem.mpr;intro j hj
    exact ind i hi j (mem_filter.mp hj).1 (mem_filter.mp hj).2
  simp [sum_eq_zero (fun i hi=>by rw [z i hi];simp [value] : ∀ i∈S,w i*value w (traceRow E S i)=0)]

omit [Fintype I] in theorem sections_add (w : V I) {S T : Finset I} (dis : Disjoint S T) :
    (fun i=>shore w S i+shore w T i)=shore w (S∪T) := by
  funext i;by_cases a : i∈S
  · have b : i∉T := fun h=>disjoint_left.mp dis a h
    simp [shore,a,b]
  · by_cases b : i∈T <;> simp [shore,a,b]

theorem cost_union (sy : Symmetric E) (w : V I) {S T : Finset I}
    (dis : Disjoint S T) (is' : Independent E S) (it : Independent E T) :
    energy (matrixOf E) (shore w (S∪T))=form (matrixOf E) (shore w S) (shore w T) := by
  have sm : symm (matrixOf E) := by
    intro i j;by_cases e : E i j
    · simp [matrixOf,e,sy e]
    · simp [matrixOf,e,show ¬E j i from fun h=>e (sy h)]
  have split := R4Rounding.splitCost (matrixOf E) sm (shore w S) (shore w T) 1 1
  simp only [one_mul,one_pow,sections_add w dis] at split
  change energy _ _=energy _ _+energy _ _+_ at split
  simpa only [independent_zero w is',independent_zero w it,zero_add] using split

omit [Fintype I] [DecidableEq I] in theorem trace_independent (sy : Symmetric E) (tf : TriangleFree E)
    (X : Finset I) (i : I) : Independent E (traceRow E X i) :=
  fun a ha b hb edge=>tf i a b (mem_filter.mp ha).2 edge (sy (mem_filter.mp hb).2)

omit [Fintype I] [DecidableEq I] in theorem trace_intersection (X Z : Finset I) (zx : Z⊆X) (i : I) :
    traceRow E Z i⊆traceRow E X i := by
  intro j hj;exact mem_filter.mpr ⟨zx (mem_filter.mp hj).1,(mem_filter.mp hj).2⟩

omit [Fintype I] in theorem trace_outside (X S T : Finset I) (tx : T⊆X) (st : Disjoint S T) (i : I) :
    traceRow E T i⊆traceRow E X i\S := by
  intro j hj;exact mem_sdiff.mpr ⟨trace_intersection X T tx i hj,fun h=>disjoint_left.mp st h (mem_filter.mp hj).1⟩

omit [Fintype I] in theorem weighted_split (w f : V I) (nn : ∀ i,0≤w i) {N A : Finset I} (sub : N⊆A)
    {l h : ℝ} (low : ∀ i∈N,f i≤l) (high : ∀ i∈A,f i≤h) :
    (∑ i∈A,w i*f i) ≤ l*value w N+h*(value w A-value w N) := by
  have part := sum_sdiff sub (f:=fun i=>w i*f i)
  have size := sum_sdiff sub (f:=w)
  have b1 := sum_le_sum (s:=N) (fun i hi=>mul_le_mul_of_nonneg_left (low i hi) (nn i))
  have b2 := sum_le_sum (s:=A\N) (fun i hi=>mul_le_mul_of_nonneg_left (high i (mem_sdiff.mp hi).1) (nn i))
  rw [←sum_mul] at b1 b2
  unfold value
  nlinarith only [part,b1,b2,congrArg (fun t : ℝ=>t*h) size]
end
end SparseHalfSuite.TraceCut
#print axioms SparseHalfSuite.TraceCut.row_on_set
#print axioms SparseHalfSuite.TraceCut.cross_on_sets
#print axioms SparseHalfSuite.TraceCut.independent_zero
#print axioms SparseHalfSuite.TraceCut.sections_add
#print axioms SparseHalfSuite.TraceCut.cost_union
#print axioms SparseHalfSuite.TraceCut.trace_independent
#print axioms SparseHalfSuite.TraceCut.trace_intersection
#print axioms SparseHalfSuite.TraceCut.trace_outside
#print axioms SparseHalfSuite.TraceCut.weighted_split

