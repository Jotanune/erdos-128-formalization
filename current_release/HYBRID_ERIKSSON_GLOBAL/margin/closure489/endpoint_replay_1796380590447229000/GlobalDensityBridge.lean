import Main_DensityBoundary
import Main_DiscreteCompletion
open Finset R3Spectral
namespace SparseHalfSuite.Cuts.GlobalDensityBridge
open Minimum PathStructure DegreeReduction FiniteRows
variable {I : Type} [Fintype I] [DecidableEq I] {E : I→I→Prop} [DecidableRel E] {w : V I}

/-- The physical cut may be given with either orientation, and need not minimize the cut cost. -/
theorem arbitrary_small_cut (sy : Symmetric E) (ir : Irreflexive E) (tf : TriangleFree E)
    (hw : capacities w) (S : Finset I) (price : insideCost (matrixOf E) w S ≤ 1/25) :
    beta (matrixOf E) w ≤ 3/125 := by
  by_cases side : value w S ≤ 1/2
  · exact one_twenty_fifth_cut E sy ir tf Completion.discrete_completion_proved hw S side price
  · have total : value w S + value w Sᶜ = 1 := by
      unfold value
      exact (sum_add_sum_compl S w).trans hw.2
    have cheap : insideCost (matrixOf E) w Sᶜ ≤ 1/25 := by
      simpa only [insideCost,compl_compl,add_comm] using price
    exact one_twenty_fifth_cut E sy ir tf Completion.discrete_completion_proved hw Sᶜ (by linarith only [side,total]) cheap

/-- BCL hypotheses are statements about ordinary unweighted graphs; the endpoints concern real weights. -/
theorem necessary (sy : Symmetric E) (ir : Irreflexive E) (tf : TriangleFree E)
    (hw : capacities w) (low : DensityCut (Set.Iio (2486/10000)) (1/25))
    (high : DensityCut (Set.Ioi (3197/10000)) (1/25))
    (bad : 3/125 < beta (matrixOf E) w) :
    (2486/10000 < 2*energy (matrixOf E) w ∧ 2*energy (matrixOf E) w < 3197/10000) ∧
    ∀ S, 1/25 < insideCost (matrixOf E) w S := by
  have expensive (S : Finset I) : 1/25 < insideCost (matrixOf E) w S := by
    by_contra! h
    exact bad.not_ge (arbitrary_small_cut sy ir tf hw S h)
  have noTail (outside : 2*energy (matrixOf E) w ≤ 2486/10000 ∨ 3197/10000 ≤ 2*energy (matrixOf E) w) : False := by
    obtain ⟨S,h⟩ := density_cut_bounds (matrixOf E) (Deletion.matrix_triangle E sy ir tf) w hw low high outside
    exact (expensive S).not_ge h
  refine ⟨⟨?_,?_⟩,expensive⟩
  · by_contra! h
    exact noTail (Or.inl h)
  · by_contra! h
    exact noTail (Or.inr h)

/-- The band prover may use a weak cut floor. This branch gives a strict global conclusion for thresholds above 3/125. -/
theorem strict_above {T : ℝ} (base : 3/125 < T) (sy : Symmetric E) (ir : Irreflexive E) (tf : TriangleFree E)
    (hw : capacities w) (low : DensityCut (Set.Iio (2486/10000)) (1/25))
    (high : DensityCut (Set.Ioi (3197/10000)) (1/25))
    (central : 2486/10000 ≤ 2*energy (matrixOf E) w → 2*energy (matrixOf E) w ≤ 3197/10000 →
      (∀ S, 1/25 ≤ insideCost (matrixOf E) w S) → beta (matrixOf E) w < T) :
    beta (matrixOf E) w < T := by
  by_contra! bad
  obtain ⟨⟨l,h⟩,cost⟩ := necessary sy ir tf hw low high (base.trans_le bad)
  exact bad.not_gt (central l.le h.le (fun S => (cost S).le))

/-- The non-strict target at the endpoint needs only a strict violator; equality is already admissible. -/
theorem endpoint (sy : Symmetric E) (ir : Irreflexive E) (tf : TriangleFree E)
    (hw : capacities w) (low : DensityCut (Set.Iio (2486/10000)) (1/25))
    (high : DensityCut (Set.Ioi (3197/10000)) (1/25))
    (central : 2486/10000 ≤ 2*energy (matrixOf E) w → 2*energy (matrixOf E) w ≤ 3197/10000 →
      (∀ S, 1/25 ≤ insideCost (matrixOf E) w S) → beta (matrixOf E) w ≤ 3/125) :
    beta (matrixOf E) w ≤ 3/125 := by
  by_contra! bad
  obtain ⟨⟨l,h⟩,cost⟩ := necessary sy ir tf hw low high bad
  exact bad.not_ge (central l.le h.le (fun S => (cost S).le))

end SparseHalfSuite.Cuts.GlobalDensityBridge
#print axioms SparseHalfSuite.Cuts.GlobalDensityBridge.arbitrary_small_cut
#print axioms SparseHalfSuite.Cuts.GlobalDensityBridge.necessary
#print axioms SparseHalfSuite.Cuts.GlobalDensityBridge.strict_above
#print axioms SparseHalfSuite.Cuts.GlobalDensityBridge.endpoint

