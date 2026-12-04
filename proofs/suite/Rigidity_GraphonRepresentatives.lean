import Rigidity_GraphonEquality

open MeasureTheory Set Filter
namespace SparseHalfSuite.Graphon
open FiniteCheck
noncomputable section
variable {X : Type} [MeasurableSpace X]

/-- Completing the sigma algebra leaves the attainable independent masses
unchanged. A representative is obtained by taking a measurable hull. -/
theorem completed_independent_masses (μ : Measure X) [IsFiniteMeasure μ] (W : X × X → ℝ) :
    μ.real '' {S | NullMeasurableSet S μ ∧ ∀ᵐ p ∂(μ.prod μ), p.1 ∈ S → p.2 ∈ S → W p=0} =
      μ.real '' {S | stableSet μ W S} := by
  ext t
  constructor
  · rintro ⟨S,⟨hs,ind⟩,rfl⟩
    let B := toMeasurable μ S
    have eq : ∀ᵐ x ∂μ,x ∈ B ↔ x ∈ S := hs.toMeasurable_ae_eq.mono fun _ h => Iff.of_eq h
    refine ⟨B,⟨measurableSet_toMeasurable _ _,?_⟩,?_⟩
    · filter_upwards [ind,Measure.quasiMeasurePreserving_fst.ae eq,Measure.quasiMeasurePreserving_snd.ae eq] with p h a b
      exact fun ha hb => h (a.mp ha) (b.mp hb)
    · simp [B,measureReal_def]
  · rintro ⟨S,⟨hs,ind⟩,rfl⟩
    exact ⟨S,⟨hs.nullMeasurableSet,ind⟩,rfl⟩

theorem kernel_invariants_congr (μ : Measure X) [IsFiniteMeasure μ] {W K : X × X → ℝ}
    (eq : W =ᵐ[μ.prod μ] K) :
    kernelAlpha μ W=kernelAlpha μ K ∧ kernelBeta μ W=kernelBeta μ K ∧
    (triangleTerm W =ᵐ[(μ.prod μ).prod μ] triangleTerm K) := by
  have stable (S) : stableSet μ W S ↔ stableSet μ K S := by
    constructor
    · rintro ⟨hm,h⟩
      exact ⟨hm,h.mp (eq.mono fun _ e yes a b => e ▸ yes a b)⟩
    · rintro ⟨hm,h⟩
      exact ⟨hm,h.mp (eq.symm.mono fun _ e yes a b => e ▸ yes a b)⟩
  have s : {S | stableSet μ W S}={S | stableSet μ K S} := Set.ext stable
  have e : kernelEnergy μ W=kernelEnergy μ K := funext (ae_energy μ eq)
  refine ⟨by rw [kernelAlpha,kernelAlpha,s],by rw [kernelBeta,kernelBeta,e],?_⟩
  have a : Measure.QuasiMeasurePreserving Prod.fst (μ.prod μ) μ := Measure.quasiMeasurePreserving_fst
  have b : Measure.QuasiMeasurePreserving Prod.snd (μ.prod μ) μ := Measure.quasiMeasurePreserving_snd
  have keep : Measure.QuasiMeasurePreserving id μ μ := MeasurePreserving.id μ |>.quasiMeasurePreserving
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae eq, (MeasureTheory.QuasiMeasurePreserving.prodMap a keep).ae eq,(MeasureTheory.QuasiMeasurePreserving.prodMap b keep).ae eq]
    with p h f g
  exact congrArg₂ (· * ·) (congrArg₂ (· * ·) h f) g

/-- Equality as a theorem on a.e. equivalence classes of graphons. Boundedness,
symmetry and the allowed range are required only almost everywhere. -/
theorem unit_interval_equality_ae {W : ℝ × ℝ → ℝ} (hm : AEMeasurable W (levelMeasure.prod levelMeasure))
    (hw : ∀ᵐ p ∂(levelMeasure.prod levelMeasure), W p ∈ Icc 0 1)
    (sy : ∀ᵐ p ∂(levelMeasure.prod levelMeasure), W p=W p.swap)
    (ht : ∫ p,triangleTerm W p ∂((levelMeasure.prod levelMeasure).prod levelMeasure)=0) :
    kernelAlpha levelMeasure W = 2/5 ∧ kernelBeta levelMeasure W = 1/50 ↔
      balancedModel levelMeasure W Pentagon.adjacent ∨ balancedModel levelMeasure W Petersen.adjacent := by
  let K (p) := max 0 (min 1 (hm.mk W p))
  have km : Measurable K := measurable_const.max (measurable_const.min hm.measurable_mk)
  have kr (p) : K p ∈ Icc 0 1 := ⟨le_max_left ..,max_le zero_le_one (min_le_left ..)⟩
  have eq : W =ᵐ[levelMeasure.prod levelMeasure] K := by
    filter_upwards [hm.ae_eq_mk,hw] with p e bound
    simp [K,← e,min_eq_right bound.2,max_eq_right bound.1]
  obtain ⟨a,b,t⟩ := kernel_invariants_congr levelMeasure eq
  have sym : ∀ᵐ p ∂(levelMeasure.prod levelMeasure), K p=K p.swap := by
    filter_upwards [eq,sy,Measure.measurePreserving_swap.quasiMeasurePreserving.ae eq] with p e h f
    exact e.symm.trans (h.trans f)
  have models {n} (H : Fin n → Fin n → Bool) : balancedModel levelMeasure W H ↔ balancedModel levelMeasure K H := by
    constructor
    · rintro ⟨c,m,k,r⟩;exact ⟨c,m,k,eq.symm.trans r⟩
    · rintro ⟨c,m,k,r⟩;exact ⟨c,m,k,eq.trans r⟩
  rw [a,b,models,models]
  exact unit_interval_equality km kr sym ((integral_congr_ae t).symm.trans ht)

end
end SparseHalfSuite.Graphon
#print axioms SparseHalfSuite.Graphon.completed_independent_masses
#print axioms SparseHalfSuite.Graphon.kernel_invariants_congr
#print axioms SparseHalfSuite.Graphon.unit_interval_equality_ae

