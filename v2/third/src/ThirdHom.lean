import ThirdEquality

open MeasureTheory Set Filter R3Spectral
namespace SparseHalfSuite.Graphon.Third
noncomputable section
variable {X J : Type} [MeasurableSpace X] [Fintype J]

/-- Pull a finite comparison graph back to the original probability space.
Neither the source nor a putative counterexample has to be a step graphon. -/
theorem finite_domination (μ : Measure X) [IsProbabilityMeasure μ]
    {W : X × X → ℝ} (mw : Measurable W) (bw : ∀ p, W p ∈ Icc 0 1)
    {r : ℝ} (low : ∀ᵐ x ∂μ, r ≤ degree μ W x)
    (c : X → J) (mc : ∀ i, MeasurableSet (block c i))
    (H : M J) (bh : ∀ i j, H i j ∈ Icc 0 1)
    (order : ∀ᵐ p ∂(μ.prod μ), W p ≤ H (c p.1) (c p.2)) :
    capacities (partMass μ c) ∧ kernelBeta μ W ≤ beta H (partMass μ c) ∧
    ∀ i,0 < partMass μ c i → r ≤ row H (partMass μ c) i := by
  letI : MeasurableSpace J := ⊤
  let U (p : X × X) := H (c p.1) (c p.2)
  have hc : Measurable c := measurable_to_countable' mc
  have bu (p) : U p ∈ Icc 0 1 := bh _ _
  have mu : Measurable U :=
    (measurable_of_countable (fun z : J × J => H z.1 z.2)).comp
      ((hc.comp measurable_fst).prodMk (hc.comp measurable_snd))
  have cap : capacities (partMass μ c) := by
    refine ⟨fun _ => measureReal_nonneg,?_⟩
    simpa using (finite_label_integral μ c mc (fun _ => 1)).symm
  have compare := beta_order μ mw mu bw bu order
  have price := complete_kernel μ c hc H (W:=U) (Filter.EventuallyEq.rfl)
  refine ⟨cap,compare.trans_eq price,?_⟩
  have rows : ∀ᵐ x ∂μ, r ≤ row H (partMass μ c) (c x) := by
    filter_upwards [low,Measure.ae_ae_of_ae_prod order] with x hx ox
    have wi : Integrable (fun y => W (x,y)) μ :=
      bounded_integrable μ (mw.comp measurable_prodMk_left) (fun _ => bw _)
    have ui : Integrable (fun y => U (x,y)) μ :=
      bounded_integrable μ (mu.comp measurable_prodMk_left) (fun _ => bu _)
    have bill : (∫ y,U (x,y) ∂μ) = row H (partMass μ c) (c x) :=
      finite_label_integral μ c mc (H (c x))
    exact hx.trans ((integral_mono_ae wi ui ox).trans_eq bill)
  intro i live
  by_contra fail
  have skip : ∀ᵐ x ∂μ,x ∉ block c i := rows.mono fun _ hx mem=>fail (mem ▸ hx)
  have null : μ (block c i) = 0 := by simpa [ae_iff] using skip
  simp [partMass,measureReal_def,null] at live
end
end SparseHalfSuite.Graphon.Third
#print axioms SparseHalfSuite.Graphon.Third.finite_domination
