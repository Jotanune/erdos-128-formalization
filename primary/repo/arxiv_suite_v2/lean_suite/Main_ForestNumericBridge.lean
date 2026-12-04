import Main_ForestNumericWitness
open Finset R3Spectral
namespace SparseHalfSuite.Cuts
open Forest Minimum PathStructure DegreeReduction FiniteRows

/-- The box tested at a terminal node is computed from its two roots and
the cuts above it. A mismatched leaf or incomplete subtree cannot pass. -/
def checkTree (box : Box):Partition NumericLeaf→Bool
  | .leaf r=>fitsBox box r.region.box && r.test
  | .split j c l r=>checkTree (leftBox box j c) l && checkTree (rightBox box j c) r

theorem numeric_tree_sound (tree : Partition NumericLeaf) (box : Box) {T : ℚ}
    (lo : bandBottom≤T) (hi : T≤bandTop) (passed : checkTree box tree=true):
    AllLeaves (fun b _=>MixedBox (T:ℝ) b) box tree:=by
  induction tree generalizing box with
  | leaf r=>
    simp only [checkTree,Bool.and_eq_true] at passed
    obtain ⟨fit,test⟩:=passed
    exact numeric_leaf_sound r fit test lo hi
  | split j c l r left right=>
    simp only [checkTree,Bool.and_eq_true] at passed
    obtain ⟨a,b⟩:=passed
    exact ⟨left _ a,right _ b⟩

def numericForest (trees : Bool→Partition NumericLeaf):Bool:=
  checkTree (forestRoot false) (trees false) && checkTree (forestRoot true) (trees true)

theorem numeric_forest_band {I : Type} [Fintype I] [DecidableEq I] {E : I→I→Prop}
    [DecidableRel E] (sy : Symmetric E) (ir : Irreflexive E) (tf : TriangleFree E) {w : V I}
    (hw : capacities w) (bcl : R4Rounding.LargeCut (2/47))
    (low : DensityCut (Set.Iio (2486/10000)) (1/25)) (high : DensityCut (Set.Ioi (3197/10000)) (1/25))
    (trees : Bool→Partition NumericLeaf) (passed : numericForest trees=true) {T : ℚ}
    (lo : bandBottom≤T) (hi : T≤bandTop) : beta (matrixOf E) w < (T:ℝ):=by
  simp only [numericForest,Bool.and_eq_true] at passed
  obtain ⟨left,right⟩:=passed
  have floor : (4899/200000:ℚ)≤T:=(by norm_num [bandBottom] : (4899/200000:ℚ)≤bandBottom).trans lo
  apply mixed_forest_closed_simplex sy ir tf hw bcl low high
    (by simpa only [Rat.cast_div,Rat.cast_ofNat] using (Rat.cast_le.mpr floor : ((4899/200000:ℚ):ℝ)≤T)) trees
  intro b
  apply numeric_tree_sound _ _ lo hi
  cases b <;> assumption

theorem numeric_forest_margin {I : Type} [Fintype I] [DecidableEq I] {E : I→I→Prop}
    [DecidableRel E] (sy : Symmetric E) (ir : Irreflexive E) (tf : TriangleFree E) {w : V I}
    (hw : capacities w) (bcl : R4Rounding.LargeCut (2/47))
    (low : DensityCut (Set.Iio (2486/10000)) (1/25)) (high : DensityCut (Set.Ioi (3197/10000)) (1/25))
    (trees : Bool→Partition NumericLeaf) (passed : numericForest trees=true):
    beta (matrixOf E) w<(49/2000:ℝ)-1/2^7000000:=by
  have h:=numeric_forest_band sy ir tf hw bcl low high trees passed shifted_in_band.1 shifted_in_band.2
  simpa only [shiftedTarget,Rat.cast_sub,Rat.cast_div,Rat.cast_pow,Rat.cast_one,Rat.cast_ofNat] using h
end SparseHalfSuite.Cuts
#print axioms SparseHalfSuite.Cuts.numeric_tree_sound
#print axioms SparseHalfSuite.Cuts.numeric_forest_band
#print axioms SparseHalfSuite.Cuts.numeric_forest_margin
