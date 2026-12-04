import Main_ForestCutTransport
open Finset R3Spectral
namespace SparseHalfSuite.Cuts
open Minimum PathStructure DegreeReduction FiniteRows
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]

/-- Passing to the strictly positive support preserves the optimum,
including for weights on the boundary of the closed simplex. -/
theorem beta_positive_support (A : M I) {w : V I} (hw : capacities w) :
    let S := univ.filter (fun i=>0<w i)
    let e := fun i : {j // j∈S}=>i.val
    let π := w ∘ e
    capacities π ∧ (∀ i,0<π i) ∧ beta (fun i j=>A (e i) (e j)) π=beta A w := by
  classical
  intro S e π
  have pushId : push e π=w := by
    funext j
    by_cases h : j∈S
    · let k : {i // i∈S} := ⟨j,h⟩
      have term i : e i=j ↔ i=k := by exact ⟨fun v=>Subtype.ext v, fun v=>congrArg e v⟩
      simp only [push,term,sum_ite_eq',mem_univ,if_true];rfl
    · have zero : w j=0 := by
        have np : ¬0<w j := by intro pos;exact h (mem_filter.mpr ⟨mem_univ _,pos⟩)
        exact le_antisymm (le_of_not_gt np) (hw.1 j)
      have neq (i : {j // j∈S}) : e i≠j := fun eq=>h (eq ▸ i.property)
      simp [push,neq,zero]
  have mass := push_mass e π;rw [pushId,hw.2] at mass
  have law : capacities π := ⟨fun i=>hw.1 i.val,mass.symm⟩
  refine ⟨law,fun i=>(mem_filter.mp i.property).2,?_⟩
  rw [ParityModel.complete_pullback e A law,pushId]
end
end SparseHalfSuite.Cuts
#print axioms SparseHalfSuite.Cuts.beta_positive_support
