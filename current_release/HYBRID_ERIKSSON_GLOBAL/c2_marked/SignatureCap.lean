import Main_DiscreteCompletion
import Main_ForestDensity
open Finset R3Spectral
namespace SparseHalfSuite.Completion
open Cuts Minimum PathStructure DegreeReduction FiniteRows TraceCut
variable {I : Type} [Fintype I] [DecidableEq I] {E : I→I→Prop} [DecidableRel E] {w : V I}
theorem large_independent_signature (sy : Symmetric E) (ir : Irreflexive E) (tf : TriangleFree E) (hw : capacities w)
    (published : DiscreteCompletion) {S : Finset I} (indS : Independent E S) (high : 371/1000≤value w S) :
    beta (matrixOf E) w≤47923/2000000 := by
  classical
  let family := (univ : Finset (Finset I)).filter (Independent E)
  have mem : S∈family := mem_filter.mpr ⟨mem_univ _,indS⟩
  obtain ⟨A,hA,maximal⟩ := exists_max_image family (value w) ⟨S,mem⟩
  have ind := (mem_filter.mp hA).2
  let a := value w A
  have low : 371/1000≤a := high.trans (maximal S mem)
  by_cases big : 1/2≤a
  · exact (large_independent hw A ind big).trans (by norm_num)
  by_cases upper : 3/8<a
  · have bill := completion_interior published E sy ir tf hw A ind upper (le_of_not_ge big)
    change _≤a*(1/2-a)/2 at bill
    have factor := mul_nonneg (sub_nonneg.mpr upper.le) (show 0≤a-1/8 by linarith)
    nlinarith only [bill,factor]
  · have paid := lower_completion sy ir tf hw A ind (fun t it=>maximal t (mem_filter.mpr ⟨mem_univ _,it⟩))
      (show 1/3≤a by linarith) (le_of_not_gt upper)
    have factor := mul_nonneg (sub_nonneg.mpr low) (show 0≤5/4-3/2*(a+371/1000) by linarith)
    change _≤lowerEnvelope a at paid
    unfold lowerEnvelope at paid;nlinarith only [paid,factor]
theorem physical_signature_cap (sy : Symmetric E) (ir : Irreflexive E) (tf : TriangleFree E) (hw : capacities w)
    (bad : 3/125≤beta (matrixOf E) w) (S : Finset I) (ind : Independent E S) :
    value w S<371/1000 := by
  by_contra! h
  have cheap := large_independent_signature sy ir tf hw discrete_completion_proved ind h
  linarith only [bad,cheap]


end SparseHalfSuite.Completion
#print axioms SparseHalfSuite.Completion.physical_signature_cap
