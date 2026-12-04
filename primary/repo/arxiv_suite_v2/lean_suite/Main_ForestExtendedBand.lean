import Main_ForestSupplementalBand
open Finset R3Spectral
namespace SparseHalfSuite.Cuts
open Forest Minimum PathStructure DegreeReduction FiniteRows
noncomputable section

/-- All terminal types use a single physical minimizing cut and the same
threshold; the geometric inventory of the two emitted trees is the input. -/
theorem extended_band_forest {I : Type} [Fintype I] [DecidableEq I] {E : I→I→Prop} [DecidableRel E]
    (sy : Symmetric E) (ir : Irreflexive E) (tf : TriangleFree E) {w : V I} (hw : capacities w)
    (bcl : R4Rounding.LargeCut (2/47)) (low : DensityCut (Set.Iio (2486/10000)) (1/25))
    (high : DensityCut (Set.Ioi (3197/10000)) (1/25))
    {T : ℚ} (lo : bandBottom≤T) (hi : T≤bandTop)
    {Label : Type} (trees : Bool→Partition Label)
    (checked : ∀ b,AllLeaves (fun box _=>BandTerminal box ∨ SupplementalBand box ∨ JointBox (T:ℝ) box)
      (forestRoot b) (trees b)) : beta (matrixOf E) w < (T:ℝ) := by
  have lower : (4899/200000:ℚ)≤T := (by norm_num [bandBottom] : (4899/200000:ℚ)≤bandBottom).trans lo
  apply mixed_forest_closed_simplex sy ir tf hw bcl low high (by simpa only [Rat.cast_div,Rat.cast_ofNat] using (Rat.cast_le.mpr lower : (((4899/200000:ℚ):ℝ))≤T)) trees
  intro b
  apply forest_leaf_mono _ _ _ (checked b)
  intro box label row
  rcases row with original|extra|joint
  · exact band_terminal_sound original lo hi
  · exact supplemental_band_sound extra lo hi
  · exact joint_box_mixed joint
end
end SparseHalfSuite.Cuts
#print axioms SparseHalfSuite.Cuts.extended_band_forest
