import PrintedBCL
open Finset R3Spectral
namespace SparseHalfSuite.Cuts.GlobalDensityBridge
open Minimum PathStructure DegreeReduction FiniteRows
variable {I : Type} [Fintype I] [DecidableEq I] {E : I→I→Prop} [DecidableRel E] {w : V I}

/-- Three certificates on closed adjacent bands can use different thresholds below their common target. -/
theorem three_bands {M a b : ℝ} (l : 2486/10000≤M) (h : M≤3197/10000)
    (low : 2486/10000≤M → M≤a → False) (center : a≤M → M≤b → False)
    (high : b≤M → M≤3197/10000 → False) : False := by
  rcases le_total M a with q|q
  · exact low l q
  rcases le_total M b with k|k
  · exact center q k
  · exact high k h

/-- All graph conditions used in the global SDP enter only on a strict violator of 3/125. -/
theorem reduced_strict {T : ℝ} (above : 3/125<T) (sy : Symmetric E) (ir : Irreflexive E)
    (tf : TriangleFree E) (hw : capacities w) (pub : PrintedBCL)
    (no_central : T≤beta (matrixOf E) w →
      2486/10000≤2*energy (matrixOf E) w → 2*energy (matrixOf E) w≤3197/10000 →
      (∀ S, 1/25≤ insideCost (matrixOf E) w S) → False) : beta (matrixOf E) w<T := by
  by_contra! h
  obtain ⟨⟨l,u⟩,i⟩:=printed_necessary sy ir tf hw pub (above.trans_le h)
  exact no_central h l.le u.le (fun S=>(i S).le)

theorem reduced_endpoint (sy : Symmetric E) (ir : Irreflexive E) (tf : TriangleFree E)
    (hw : capacities w) (pub : PrintedBCL)
    (no_central : 3/125 < beta (matrixOf E) w →
      2486/10000≤2*energy (matrixOf E) w → 2*energy (matrixOf E) w≤3197/10000 →
      (∀ S, 1/25≤ insideCost (matrixOf E) w S) → False) : beta (matrixOf E) w≤3/125 := by
  by_contra! h
  obtain ⟨⟨l,u⟩,i⟩:=printed_necessary sy ir tf hw pub h
  exact no_central h l.le u.le (fun S=>(i S).le)

end SparseHalfSuite.Cuts.GlobalDensityBridge
#print axioms SparseHalfSuite.Cuts.GlobalDensityBridge.reduced_strict
#print axioms SparseHalfSuite.Cuts.GlobalDensityBridge.reduced_endpoint


