import Main_SmallFace
open Finset R3Spectral
namespace SparseHalfSuite.DegreeReduction
open Minimum PathStructure
noncomputable section

def Independent {I : Type} (E : I→I→Prop) (s : Finset I) : Prop := ∀ i∈s,∀ j∈s,¬E i j
def value {I : Type} (w : V I) (s : Finset I) := ∑ i∈s,w i

/-- The published independent-set completion inequality, only in its upper branch. -/
def CompletionBound : Prop := ∀ (I : Type) [Fintype I] [DecidableEq I] (E : I→I→Prop)
    [DecidableRel E], Symmetric E → Irreflexive E → TriangleFree E → ∀ w : V I,capacities w →
    ∀ s : Finset I,Independent E s → (∀ t,Independent E t → value w t≤value w s) →
    2/5≤value w s → value w s≤1/2 →
    beta (matrixOf E) w≤value w s*(1/2-value w s)/2

theorem large_independent {I : Type} [Fintype I] [DecidableEq I] {E : I→I→Prop} [DecidableRel E]
    {w : V I} (hw : capacities w) (s : Finset I) (ind : Independent E s) (mass : 1/2≤value w s) :
    beta (matrixOf E) w≤0 := by
  let k := (1/2)/value w s
  have pos : 0<value w s := by linarith
  have k0 : 0≤k := div_nonneg (by norm_num) pos.le
  have k1 : k≤1 := (div_le_one pos).mpr mass
  let f (i : I) := if i∈s then k*w i else 0
  have half : f∈halves w := by
    refine ⟨fun i=>?_,?_⟩
    · by_cases inside : i∈s
      · simp [f,inside,mul_nonneg k0 (hw.1 i),mul_le_of_le_one_left (hw.1 i) k1]
      · simp [f,inside,hw.1 i]
    · simp [f,Finset.sum_ite_mem,←Finset.mul_sum,k,value];field_simp [show (∑ i∈s,w i)≠0 from pos.ne'];ring
  have zero : energy (matrixOf E) f=0 := by
    unfold energy R4Rounding.cost form row
    have bill i : f i*(∑ j,matrixOf E i j*f j)=0 := by
      by_cases inside : i∈s
      · have term j : matrixOf E i j*f j=0 := by
          by_cases hj : j∈s
          · simp [matrixOf,ind i inside j hj]
          · simp [f,hj]
        simp [term]
      · simp [f,inside]
    simp [bill]
  exact (beta_le hw half).trans_eq zero

theorem independence_lt {I : Type} [Fintype I] [DecidableEq I] (E : I→I→Prop) [DecidableRel E]
    (sy : Symmetric E) (ir : Irreflexive E) (tf : TriangleFree E) {w : V I} (hw : capacities w)
    (bad : 1/50<beta (matrixOf E) w) (external : CompletionBound) :
    ∀ s,Independent E s → value w s<2/5 := by
  classical
  let sets := (univ : Finset (Finset I)).filter (Independent E)
  intro t ht
  have mem : t∈sets := mem_filter.mpr ⟨mem_univ _,ht⟩
  obtain ⟨s,hs,maximal⟩ := exists_max_image sets (value w) ⟨t,mem⟩
  have stable := (mem_filter.mp hs).2
  have hm := maximal t mem
  by_contra! h
  have lower : 2/5≤value w s := h.trans hm
  by_cases big : 1/2≤value w s
  · have := large_independent hw s stable big;linarith
  · have upper := external I E sy ir tf w hw s stable
        (fun j hj=>maximal j (mem_filter.mpr ⟨mem_univ _,hj⟩)) lower (le_of_not_ge big)
    have prod := mul_nonneg (sub_nonneg.mpr lower) (show 0≤value w s-1/10 by linarith)
    nlinarith
end
end SparseHalfSuite.DegreeReduction
#print axioms SparseHalfSuite.DegreeReduction.large_independent
#print axioms SparseHalfSuite.DegreeReduction.independence_lt
