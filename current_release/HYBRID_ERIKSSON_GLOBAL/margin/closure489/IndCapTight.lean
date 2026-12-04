import Main_DiscreteCompletion
import Main_ForestDensity
open Finset R3Spectral
namespace SparseHalfSuite.Completion
open Cuts Minimum PathStructure DegreeReduction FiniteRows TraceCut
variable {I : Type} [Fintype I] [DecidableEq I] {E : I→I→Prop} [DecidableRel E] {w : V I}
theorem large_independent_at_tight (sy : Symmetric E) (ir : Irreflexive E) (tf : TriangleFree E) (hw : capacities w)
    (published : DiscreteCompletion) {S : Finset I} (indS : Independent E S) (high : 919/2500≤value w S) :
    beta (matrixOf E) w≤152779/6250000 := by
  classical
  let family := (univ : Finset (Finset I)).filter (Independent E)
  have mem : S∈family := mem_filter.mpr ⟨mem_univ _,indS⟩
  obtain ⟨A,hA,maximal⟩ := exists_max_image family (value w) ⟨S,mem⟩
  have ind := (mem_filter.mp hA).2
  let a := value w A
  have low : 919/2500≤a := high.trans (maximal S mem)
  by_cases big : 1/2≤a
  · exact (large_independent hw A ind big).trans (by norm_num)
  by_cases upper : 3/8<a
  · have bill := completion_interior published E sy ir tf hw A ind upper (le_of_not_ge big)
    change _≤a*(1/2-a)/2 at bill
    have factor := mul_nonneg (sub_nonneg.mpr upper.le) (show 0≤a-1/8 by linarith)
    nlinarith only [bill,factor]
  · have paid := lower_completion sy ir tf hw A ind (fun t it=>maximal t (mem_filter.mpr ⟨mem_univ _,it⟩))
      (show 1/3≤a by linarith) (le_of_not_gt upper)
    have factor := mul_nonneg (sub_nonneg.mpr low) (show 0≤5/4-3/2*(a+919/2500) by linarith)
    change _≤lowerEnvelope a at paid
    unfold lowerEnvelope at paid;nlinarith only [paid,factor]
theorem tight_independent_cap (sy : Symmetric E) (ir : Irreflexive E) (tf : TriangleFree E) (hw : capacities w)
    (bad : 488999/20000000≤beta (matrixOf E) w) (S : Finset I) (ind : Independent E S) :
    value w S<919/2500 := by
  by_contra! h
  have cheap := large_independent_at_tight sy ir tf hw discrete_completion_proved ind h
  linarith only [bad,cheap]

theorem tight_density_upper (sy : Symmetric E) (ir : Irreflexive E) (tf : TriangleFree E) (hw : capacities w)
    (external : DensityCut (Set.Ioi (3197/10000)) (1/25))
    (bad : 488999/20000000≤beta (matrixOf E) w) : 2*energy (matrixOf E) w≤3197/10000 := by
  exact le_of_not_gt (forest_density_band E sy ir tf hw discrete_completion_proved isOpen_Ioi external (by linarith only [bad]))

end SparseHalfSuite.Completion
#print axioms SparseHalfSuite.Completion.tight_independent_cap
#print axioms SparseHalfSuite.Completion.tight_density_upper
