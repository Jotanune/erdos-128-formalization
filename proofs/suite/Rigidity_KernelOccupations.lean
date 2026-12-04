import Rigidity_KernelEnergy

open MeasureTheory Set Filter Finset R3Spectral
namespace SparseHalfSuite.Graphon
noncomputable section
variable {X I : Type} [MeasurableSpace X] [Fintype I]

def physical (μ : Measure X) : Set (X → ℝ) :=
  {f | Integrable f μ ∧ (∀ᵐ x ∂μ, f x ∈ Set.Icc 0 1) ∧ (∫ x, f x ∂μ) = 1/2}
def partMass (μ : Measure X) (c : X → I) (i : I) := μ.real (block c i)

theorem occupation_total (μ : Measure X) (c : X → I) (hc : ∀ i, MeasurableSet (block c i))
    {f : X → ℝ} (hf : Integrable f μ) : ∑ i, occupation μ c f i = ∫ x, f x ∂μ := by
  simpa using (block_integral μ c hc hf (fun _ => 1)).symm

theorem aggregate_half (μ : Measure X) [IsFiniteMeasure μ] (c : X → I)
    (hc : ∀ i, MeasurableSet (block c i)) {f : X → ℝ} (hf : f ∈ physical μ) :
    occupation μ c f ∈ halves (partMass μ c) := by
  obtain ⟨int,bounds,quota⟩ := hf
  refine ⟨fun i => ⟨integral_nonneg_of_ae (ae_restrict_of_ae (bounds.mono fun _ h => h.1)), ?_⟩,
    (occupation_total μ c hc int).trans quota⟩
  have up := integral_mono_ae int.integrableOn (integrable_const (1 : ℝ))
    (ae_restrict_of_ae (s := block c i) (bounds.mono fun _ h => h.2))
  simpa [occupation,partMass,setIntegral_const] using up

theorem lift_half (μ : Measure X) [IsFiniteMeasure μ] [MeasurableSpace I] [MeasurableSingletonClass I]
    (c : X → I) (hc : Measurable c) {u : V I} (hu : u ∈ halves (partMass μ c)) :
    ∃ f ∈ physical μ, occupation μ c f = u := by
  let k := fun i => u i / partMass μ c i
  have mk : Measurable k := measurable_of_countable k
  have hb (i : I) : MeasurableSet (block c i) := hc (measurableSet_singleton i)
  have non i : 0 ≤ partMass μ c i := ENNReal.toReal_nonneg
  have bounds i : k i ∈ Set.Icc 0 1 := by
    refine ⟨div_nonneg (hu.1 i).1 (non i), ?_⟩
    by_cases zero : partMass μ c i = 0
    · simp [k,zero]
    · exact (div_le_one (lt_of_le_of_ne (non i) (Ne.symm zero))).mpr (hu.1 i).2
  have int : Integrable (fun x => k (c x)) μ := (integrable_const (1 : ℝ)).mono'
    (mk.comp hc).aestronglyMeasurable (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs,abs_of_nonneg (bounds _).1]; exact (bounds _).2)
  have masses : occupation μ c (fun x => k (c x)) = u := by
    ext i
    change (∫ x in block c i, k (c x) ∂μ) = u i
    rw [setIntegral_congr_fun (hb i) (g := fun _ => k i) (fun _ hx => congrArg k hx),
        setIntegral_const, smul_eq_mul]
    change partMass μ c i * (u i / partMass μ c i) = u i
    by_cases zero : partMass μ c i = 0
    · have eq := le_antisymm ((hu.1 i).2.trans_eq zero) (hu.1 i).1
      simp [zero,eq]
    · field_simp
  exact ⟨_,⟨int, Eventually.of_forall fun x => bounds (c x), by
    rw [← occupation_total μ c hb int, masses]; exact hu.2⟩,masses⟩

end
end SparseHalfSuite.Graphon
#print axioms SparseHalfSuite.Graphon.occupation_total
#print axioms SparseHalfSuite.Graphon.aggregate_half
#print axioms SparseHalfSuite.Graphon.lift_half

