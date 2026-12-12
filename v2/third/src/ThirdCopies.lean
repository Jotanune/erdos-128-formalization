import ThirdSampling
import ThirdChvatal

open MeasureTheory Set Filter R3Spectral Finset
namespace SparseHalfSuite.Graphon.Third
open ChvatalModel ChvatalModel.Supports
noncomputable section
variable {X : Type} [MeasurableSpace X] {n : ℕ}

def copies (W : X × X → ℝ) (N : Fin n → Finset (Fin n)) :
    Set (Fin n → X) := {t | ∀ i j,j∈N i → 0 < W (t j,t i)}

theorem measurable_copies {W : X × X → ℝ} (mw : Measurable W) (N : Fin n → Finset (Fin n)) :
    MeasurableSet (copies W N) := by
  have eq : copies W N = ⋂ i, ⋂ j, ⋂ (_ : j∈N i), {t | 0 < W (t j,t i)} := by
    ext t
    simp [copies]
  rw [eq]
  refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
    MeasurableSet.iInter fun _ => ?_
  have mp : Measurable (fun t : Fin n → X => (t j,t i)) :=
    (measurable_pi_apply j).prodMk (measurable_pi_apply i)
  exact measurableSet_lt measurable_const (mw.comp mp)

theorem incident_mass (μ : Measure X) [IsFiniteMeasure μ] {W : X × X → ℝ}
    (mw : Measurable W) (bw : ∀ p,W p ∈ Set.Icc 0 1) (x : X) :
    degree μ W x ≤ μ.real (neighbours W x) := by
  have ms : MeasurableSet (neighbours W x) := measurable_prodMk_left (measurable_edges mw)
  have f : Integrable (fun y => W (x,y)) μ :=
    bounded_integrable μ (mw.comp measurable_prodMk_left) (fun _ => bw _)
  have g : Integrable ((neighbours W x).indicator (fun _ => (1:ℝ))) μ :=
    (integrable_const _).indicator ms
  have bound : degree μ W x ≤ ∫ y,(neighbours W x).indicator (fun _ => (1:ℝ)) y ∂μ := by
    apply integral_mono f g
    intro y
    by_cases h : y ∈ neighbours W x
    · rw [indicator_of_mem h];exact (bw _).2
    · rw [indicator_of_notMem h];exact not_lt.mp h
  simpa [integral_indicator ms] using bound

/-- Positive occurrence is measured in the independent product, with
no distinctness conditioning and no rectangular-block assumption. -/
theorem occurrence_cover (μ : Measure X) [IsProbabilityMeasure μ]
    {W : X × X → ℝ} (mw : Measurable W) (bw : ∀ p,W p ∈ Set.Icc 0 1)
    (ht : ∫ t,triangleTerm W t ∂((μ.prod μ).prod μ) = 0)
    (low : ∀ᵐ x ∂μ, 1/3 ≤ degree μ W x)
    (N : Fin (n+1) → Finset (Fin (n+1))) (loopless : ∀ i,i∉N i)
    (witness : 0 < iid μ (n+1) (copies W N)) :
    ∃ S : Fin (n+1) → Set X, (∀ i,stableSet μ W (S i)) ∧
      (∀ i,1/3 ≤ μ.real (S i)) ∧
      (∀ i j,j∈N i → ∀ᵐ x ∂μ,x∈S i → x∉S j) ∧
      ∀ i, 0 < μ {x | N i ⊆ trace S x} := by
  have good : ∀ᵐ t ∂iid μ (n+1), ∀ i, stableSet μ W (neighbours W (t i)) ∧
      1/3 ≤ degree μ W (t i) := ae_all_iff.mpr fun i =>
    single_ae μ i ((neighbours_stable μ mw bw ht).and low)
  have cuts : ∀ᵐ t ∂iid μ (n+1), ∀ i j,j∈N i → 0 < W (t j,t i) →
      ∀ᵐ x ∂μ, ¬(0 < W (t j,x) ∧ 0 < W (t i,x)) := by
    apply ae_all_iff.mpr
    intro i
    apply ae_all_iff.mpr
    intro j
    by_cases h : j∈N i
    · have ne : i ≠ j := by rintro rfl;exact loopless _ h
      exact (pair_ae μ ne (disjoint_neighbors μ mw bw ht)).mono fun _ d _ => d
    · exact Eventually.of_forall fun _ w => False.elim (h w)
  have live := ae_all_iff.mpr fun i => coordinate_positive μ i (measurable_copies mw N)
  have together := good.and (cuts.and live)
  have ex : ∃ t, t ∈ copies W N ∧ (∀ i,stableSet μ W (neighbours W (t i)) ∧
      1/3 ≤ degree μ W (t i)) ∧ (∀ i j,j∈N i → 0 < W (t j,t i) →
      ∀ᵐ x ∂μ, ¬(0 < W (t j,x) ∧ 0 < W (t i,x))) ∧
      ∀ i,t∈copies W N → 0 < μ {x | Function.update t i x ∈ copies W N} := by
    by_contra miss
    have skip := together.mono fun t hp => show t ∉ copies W N from fun c => miss ⟨t,c,hp⟩
    exact witness.ne' (by simpa [ae_iff] using skip)
  obtain ⟨t,lab,ok,edges,each⟩ := ex
  refine ⟨fun i => neighbours W (t i),fun i => (ok i).1,
    fun i => (ok i).2.trans (incident_mass μ mw bw _),?_,?_⟩
  · intro i j h
    exact (edges i j h (lab i j h)).mono fun _ no a b => no ⟨b,a⟩
  · intro i
    apply (each i lab).trans_le
    apply measure_mono
    intro x h j hj
    have ne : j ≠ i := by rintro rfl;exact loopless _ hj
    rw [trace_iff]
    change 0 < W (t j,x)
    simpa [Function.update_of_ne ne] using h i j hj
end
end SparseHalfSuite.Graphon.Third
#print axioms SparseHalfSuite.Graphon.Third.measurable_copies
#print axioms SparseHalfSuite.Graphon.Third.incident_mass
#print axioms SparseHalfSuite.Graphon.Third.occurrence_cover
