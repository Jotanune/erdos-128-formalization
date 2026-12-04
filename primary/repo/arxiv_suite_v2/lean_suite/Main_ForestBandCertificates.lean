import Main_ForestOuterBandAccepted
import Main_ForestPureBandAccepted
import Main_ForestNeighbourBandAccepted
import Main_ForestMixedCertificates
open Finset R3Spectral
namespace SparseHalfSuite.Cuts
open Forest Minimum PathStructure DegreeReduction FiniteRows
noncomputable section

def BandTerminal (leaf : Box) : Prop:=
  (∃ b∈ForestOuterAccepted.records,BoxWithin leaf b.box) ∨
  (∃ b∈ForestPureAccepted.records,BoxWithin leaf b.box) ∨
  (∃ b w,(b,w)∈ForestNeighbourBandAccepted.records ∧ BoxWithin leaf b.box)

theorem band_terminal_sound {leaf : Box} (h : BandTerminal leaf) {T : ℚ} (lo : bandBottom≤T) (hi : T≤bandTop) :
    MixedBox T leaf := by
  intro x z i L hit phys pure neighbour
  rcases h with outer|pureRow|marked
  · obtain ⟨b,mem,sub⟩:=outer
    exact False.elim (OuterBand.all_thresholds b mem lo hi (inherits_box sub hit) phys)
  · obtain ⟨b,mem,sub⟩:=pureRow
    exact False.elim (PureBand.all_thresholds b mem lo hi (inherits_box sub hit) phys pure)
  · obtain ⟨b,w,mem,sub⟩:=marked
    exact False.elim (ForestNeighbourBandAccepted.physical_exclusion b w mem lo hi (inherits_box sub hit) phys neighbour)

theorem recorded_displaced_forest {I : Type} [Fintype I] [DecidableEq I] {E : I→I→Prop} [DecidableRel E]
    (sy : Symmetric E) (ir : Irreflexive E) (tf : TriangleFree E) {w : V I} (hw : capacities w)
    (bcl : R4Rounding.LargeCut (2/47)) (low : DensityCut (Set.Iio (2486/10000)) (1/25))
    (high : DensityCut (Set.Ioi (3197/10000)) (1/25))
    {Label : Type} (trees : Bool→Partition Label)
    (checked : ∀ b,AllLeaves (fun box _=>BandTerminal box ∨ JointBox (shiftedTarget:ℝ) box) (forestRoot b) (trees b)) :
    beta (matrixOf E) w < (49/2000:ℝ)-1/2^7000000 := by
  have bound : (4899/200000:ℝ)≤(shiftedTarget:ℝ) := by
    have lowBand : (4899/200000:ℚ)≤bandBottom := by norm_num [bandBottom]
    simpa only [Rat.cast_div,Rat.cast_ofNat] using (Rat.cast_le.mpr (lowBand.trans shifted_in_band.1) : (((4899/200000:ℚ):ℝ))≤shiftedTarget)
  have proof:=mixed_forest_closed_simplex sy ir tf hw bcl low high bound trees (fun b=>
    forest_leaf_mono _ _ (fun cell l (ok : BandTerminal cell ∨ JointBox (shiftedTarget:ℝ) cell)=>
      ok.elim (fun h=>band_terminal_sound h shifted_in_band.1 shifted_in_band.2) joint_box_mixed) (checked b))
  simpa only [shiftedTarget,Rat.cast_sub,Rat.cast_div,Rat.cast_pow,Rat.cast_one,Rat.cast_ofNat] using proof
end
end SparseHalfSuite.Cuts
#print axioms SparseHalfSuite.Cuts.band_terminal_sound
#print axioms SparseHalfSuite.Cuts.recorded_displaced_forest
