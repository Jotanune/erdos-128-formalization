import Rigidity_KernelMaximalBuy

open MeasureTheory Set Filter
namespace SparseHalfSuite.Graphon
noncomputable section
variable {X : Type} [MeasurableSpace X]

/-- A dominated measure admits a measurable support in the sense of null sets.
This construction does not require a topological support or a choice of density. -/
theorem null_support (μ : Measure X) [IsProbabilityMeasure μ] {ν : Measure X} (le : ν ≤ μ) :
    ∃ B : MeasSet X, μ.restrict B.val ≪ ν ∧ ν.real univ ≤ μ.real B.val := by
  letI : IsFiniteMeasure ν := ⟨lt_of_le_of_lt (le univ) (measure_lt_top μ univ)⟩
  let ok (S : MeasSet X) := ν S.val=0
  obtain ⟨M,_,null,maximal⟩ := maximal_extension μ ok
    (fun s _ good => measure_iUnion_null (fun i => good i))
    ⟨∅,MeasurableSet.empty⟩ (measure_empty)
  refine ⟨⟨M.valᶜ,M.property.compl⟩,Measure.AbsolutelyContinuous.mk (fun S hs hν => ?_),?_⟩
  · have bound := maximal ⟨M.val ∪ S,M.property.union hs⟩ subset_union_left (measure_union_null null hν)
    have diff : μ.real ((M.val ∪ S) \ M.val)=0 := by
      rw [measureReal_diff subset_union_left M.property]
      exact sub_eq_zero.mpr (le_antisymm bound (measureReal_mono subset_union_left))
    rw [Measure.restrict_apply hs]
    have eq : S ∩ M.valᶜ = (M.val ∪ S) \ M.val := by ext x; simp
    exact eq ▸ ((measureReal_eq_zero_iff (measure_ne_top μ _)).mp diff)
  · have z := (measureReal_eq_zero_iff (measure_ne_top ν M.val)).2 null
    have same : ν.real M.valᶜ=ν.real univ := by rw [measureReal_compl M.property,z,sub_zero]
    rw [← same]
    exact ENNReal.toReal_mono (measure_ne_top μ _) (le _)

end
end SparseHalfSuite.Graphon
#print axioms SparseHalfSuite.Graphon.null_support

