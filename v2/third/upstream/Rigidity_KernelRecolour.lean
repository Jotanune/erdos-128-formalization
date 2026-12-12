import Rigidity_KernelFourPrices

open MeasureTheory Set Filter Finset
namespace SparseHalfSuite.Graphon
noncomputable section
variable {X I J : Type} [MeasurableSpace X] [Fintype I] [DecidableEq J]

theorem positive_block_ae (μ : Measure X) [IsFiniteMeasure μ] (c : X → I) :
    ∀ᵐ x ∂μ, 0 < partMass μ c (c x) := by
  have avoid (i : I) : ∀ᵐ x ∂μ, c x = i → 0 < partMass μ c i := by
    by_cases h : 0 < partMass μ c i
    · exact Eventually.of_forall fun _ _ => h
    · have zero : μ (block c i) = 0 := by
        by_contra n
        exact h (ENNReal.toReal_pos n (measure_ne_top _ _))
      have off : ∀ᵐ x ∂μ, x ∉ block c i := by simpa [ae_iff] using zero
      exact off.mono fun _ n h => False.elim (n h)
  filter_upwards [ae_all_iff.mpr avoid] with x hx
  exact hx _ rfl

theorem recolour_masses (μ : Measure X) [IsFiniteMeasure μ] (c : X → I)
    (hc : ∀ i, MeasurableSet (block c i)) (φ : I → J) :
    partMass μ (φ ∘ c) = push φ (partMass μ c) := by
  classical
  ext j
  let S := block (φ ∘ c) j
  have hs : MeasurableSet S := by
    have eq : S = ⋃ i ∈ (univ.filter (fun i => φ i = j)), block c i := by
      ext x
      simp only [Set.mem_iUnion,Finset.mem_filter,Finset.mem_univ,true_and]
      exact ⟨fun h => ⟨c x,h,rfl⟩,fun ⟨i,h,eq⟩ => (congrArg φ eq).trans h⟩
    rw [eq];exact MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun _ => hc i
  have bill := block_integral μ c hc (integrable_const (μ := μ) (1:ℝ)) (fun i => if φ i=j then 1 else 0)
  have lhs (x : X) : (if φ (c x)=j then 1 else 0:ℝ)*1 = S.indicator (fun _ => (1:ℝ)) x := by
    by_cases h : φ (c x)=j
    · simp [Set.indicator_of_mem (show x ∈ S from h),h]
    · simp [Set.indicator_of_notMem (show x ∉ S from h),h]
  simp_rw [lhs] at bill
  rw [integral_indicator hs,setIntegral_const,smul_eq_mul,mul_one] at bill
  change μ.real S = ∑ i, if φ i=j then partMass μ c i else 0
  rw [bill]
  apply sum_congr rfl
  intro i _
  by_cases h : φ i=j <;> simp [h,occupation,partMass,setIntegral_const]

end
end SparseHalfSuite.Graphon
#print axioms SparseHalfSuite.Graphon.positive_block_ae
#print axioms SparseHalfSuite.Graphon.recolour_masses

