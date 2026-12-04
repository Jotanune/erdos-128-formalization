import SignatureCap
open Finset R3Spectral
namespace SparseHalfSuite.Completion
open Cuts Minimum PathStructure DegreeReduction FiniteRows TraceCut
variable {I : Type} [Fintype I] [DecidableEq I] {E : I → I → Prop} [DecidableRel E] {w : V I}

theorem independent_cap_parametric (sy : Symmetric E) (ir : Irreflexive E) (tf : TriangleFree E)
    (hw : capacities w) {b a₀ : ℝ} (bad : b ≤ beta (matrixOf E) w)
    (left : 1/3 ≤ a₀) (right : a₀ ≤ 3/8) (small : lowerEnvelope a₀ < b)
    (large : 3/128 < b) (S : Finset I) (indS : Independent E S) : value w S < a₀ := by
  by_contra! h
  classical
  let fam := (univ : Finset (Finset I)).filter (Independent E)
  have mem : S ∈ fam := mem_filter.mpr ⟨mem_univ _,indS⟩
  obtain ⟨A,hA,hmax⟩:=exists_max_image fam (value w) ⟨S,mem⟩
  let a := value w A
  have high : a₀ ≤ a := h.trans (hmax S mem)
  have ind := (mem_filter.mp hA).2
  by_cases big : 1/2 ≤ a
  · have cheap := large_independent hw A ind big
    linarith only [cheap,bad,large]
  by_cases upper : 3/8 < a
  · have bill := completion_interior discrete_completion_proved E sy ir tf hw A ind upper (le_of_not_ge big)
    change _ ≤ a*(1/2-a)/2 at bill
    have product := mul_nonneg (sub_nonneg.mpr upper.le) (show 0 ≤ a-1/8 by linarith)
    nlinarith only [bill,product,bad,large]
  · have low := lower_completion sy ir tf hw A ind (fun t it=>hmax t (mem_filter.mpr ⟨mem_univ _,it⟩))
      (show 1/3 ≤ a by linarith) (le_of_not_gt upper)
    have factor := mul_nonneg (sub_nonneg.mpr high) (show 0 ≤ 5/4-3/2*(a+a₀) by linarith)
    change _ ≤ lowerEnvelope a at low
    unfold lowerEnvelope at small low
    nlinarith only [small,low,bad,factor]

theorem signature_cap_239 (sy : Symmetric E) (ir : Irreflexive E) (tf : TriangleFree E) (hw : capacities w)
    (bad : 239/10000 ≤ beta (matrixOf E) w) (S : Finset I) (indS : Independent E S) :
    value w S < 93/250 :=
  independent_cap_parametric sy ir tf hw bad (by norm_num) (by norm_num) (by norm_num [lowerEnvelope]) (by norm_num) S indS

theorem signature_cap_2375 (sy : Symmetric E) (ir : Irreflexive E) (tf : TriangleFree E) (hw : capacities w)
    (bad : 19/800 ≤ beta (matrixOf E) w) (S : Finset I) (indS : Independent E S) :
    value w S < 373/1000 :=
  independent_cap_parametric sy ir tf hw bad (by norm_num) (by norm_num) (by norm_num [lowerEnvelope]) (by norm_num) S indS
end SparseHalfSuite.Completion
#print axioms SparseHalfSuite.Completion.signature_cap_239
#print axioms SparseHalfSuite.Completion.signature_cap_2375
