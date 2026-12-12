import Rigidity_KernelMatching
import Rigidity_PairCount

open MeasureTheory Set Filter
namespace SparseHalfSuite.Graphon
noncomputable section
variable {X J : Type} [MeasurableSpace X] [Countable J] [DecidableEq J]

/-- Lift the desired block masses to a measurable occupancy, including parts of mass zero. -/
theorem lift_countable {I : Type} [Countable I] (μ : Measure X) [IsFiniteMeasure μ]
    (c : X → I) (hc : ∀ i, MeasurableSet (block c i)) (w : I → ℝ)
    (bounds : ∀ i, w i ∈ Icc 0 (partMass μ c i)) (sum : HasSum w (1/2)) :
    ∃ f ∈ physical μ, occupation μ c f = w := by
  letI : MeasurableSpace I := ⊤
  have mc : Measurable c := measurable_to_countable' hc
  let k := fun i => w i / partMass μ c i
  have kr i : k i ∈ Icc 0 1 := by
    have non : 0 ≤ partMass μ c i := ENNReal.toReal_nonneg
    refine ⟨div_nonneg (bounds i).1 non,?_⟩
    by_cases zero : partMass μ c i = 0
    · simp [k,zero]
    · exact (div_le_one (lt_of_le_of_ne non (Ne.symm zero))).mpr (bounds i).2
  have int : Integrable (fun x => k (c x)) μ := (integrable_const (1 : ℝ)).mono'
    ((measurable_of_countable k).comp mc).aestronglyMeasurable (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs,abs_of_nonneg (kr _).1]; exact (kr _).2)
  have mass : occupation μ c (fun x => k (c x)) = w := by
    ext i
    unfold occupation
    rw [setIntegral_congr_fun (hc i) (g := fun _ => k i) (fun _ hx => congrArg k hx),
        setIntegral_const,smul_eq_mul]
    change partMass μ c i*(w i/partMass μ c i) = w i
    by_cases zero : partMass μ c i=0
    · have eq := le_antisymm ((bounds i).2.trans_eq zero) (bounds i).1
      simp [zero,eq]
    · field_simp
  have all := block_series μ c hc int
  rw [mass] at all
  exact ⟨_,⟨int,Eventually.of_forall fun x => kr (c x),all.unique sum⟩,mass⟩

theorem matching_half (μ : Measure X) [IsFiniteMeasure μ] (c : X → ShoreLabel J)
    (hc : ∀ i, MeasurableSet (block c i)) (a r : ℝ) (u v z : J → ℝ)
    (masses : partMass μ c = sideValues a r u v) (a0 : 0 ≤ a) (r0 : 0 ≤ r)
    (cap : ∀ i, z i ∈ Icc 0 (u i)) (v0 : ∀ i, 0 ≤ v i)
    (sz : Summable z) (sv : Summable v) (sp : Summable (fun i => z i*v i))
    (quota : r+(∑' i,z i)+(∑' i,v i)=1/2) :
    ∃ f ∈ physical μ, kernelEnergy μ (fun p => matchingBill (c p.1) (c p.2)) f = ∑' i,z i*v i := by
  let w := sideValues 0 r z v
  have legal (i : ShoreLabel J) : w i ∈ Icc 0 (partMass μ c i) := by
    rw [masses]
    rcases i with (b|i)|i
    · cases b <;> simp [w,sideValues,r0,a0]
    · exact cap i
    · exact ⟨v0 i,le_rfl⟩
  have total : HasSum w (1/2) := by simpa [w,quota] using shore_sum 0 r sz sv
  obtain ⟨f,hf,occ⟩ := lift_countable μ c hc w legal total
  refine ⟨f,hf,?_⟩
  have e := countable_energy μ c hc matchingBill matching_range hf.1
  rw [occ] at e
  have outer := e.summable.tsum_prod
  rw [e.tsum_eq] at outer
  simp_rw [show ∀ s : ShoreLabel J,
      (∑' t, matchingBill s t*(w s*w t)) = sideValues 0 0 (fun i => z i*v i) (fun i => z i*v i) s
      from matching_rows z v] at outer
  rw [(shore_sum 0 0 sp sp).tsum_eq] at outer
  linarith

end
end SparseHalfSuite.Graphon
#print axioms SparseHalfSuite.Graphon.lift_countable
#print axioms SparseHalfSuite.Graphon.matching_half

