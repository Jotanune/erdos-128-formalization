import Main_ForestArchiveShape
open Finset R3Spectral
namespace SparseHalfSuite.Cuts.Archive
open Forest Minimum PathStructure DegreeReduction FiniteRows

/-- A batch contributes only boxes for which its successful numerical check has
already been specialized to a physical statement on the whole target band. -/
structure CertifiedBox where
  region : OuterRecord
  law : ∀ {T : ℚ}, bandBottom≤T → T≤bandTop → MixedBox (T:ℝ) region.box

def fromNumeric (r : NumericLeaf) (h : r.test=true) : CertifiedBox where
  region := r.region
  law := by
    intro T lo hi
    have self : fitsBox r.region.box r.region.box=true := by simp [fitsBox]
    exact numeric_leaf_sound r self h lo hi

def Shape.matchIndex (book : ℕ → Option CertifiedBox) : Shape → Box → Bool
  | .leaf i _, b =>
    match book i with
    | none => false
    | some row => fitsBox b row.region.box
  | .split j l r, b =>
    let q := midpoint b j
    l.matchIndex book (leftBox b j q) && r.matchIndex book (rightBox b j q)

theorem index_sound (t : Shape) (book : ℕ→Option CertifiedBox) (b : Box)
    (accepted : t.matchIndex book b=true) {T : ℚ} (lo : bandBottom≤T) (hi : T≤bandTop) :
    AllLeaves (fun cell _ => MixedBox (T:ℝ) cell) b (t.partition b) := by
  induction t generalizing b with
  | leaf i tag =>
    cases h : book i with
    | none => simp [Shape.matchIndex,h] at accepted
    | some row =>
      have within : BoxWithin b row.region.box := fits_box_sound (by simpa [Shape.matchIndex,h] using accepted)
      intro x z i L point outer pure neigh
      exact row.law lo hi x z i L (inherits_box within point) outer pure neigh
  | split j l r hl hr =>
    obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp accepted
    exact ⟨hl _ left,hr _ right⟩

def checkIndex (book : ℕ→Option CertifiedBox) (tape : String) : Bool :=
  match readForest tape with
  | none => false
  | some (l,r) => l.matchIndex book (forestRoot false) && r.matchIndex book (forestRoot true)

theorem indexed_margin {I : Type} [Fintype I] [DecidableEq I] {E : I→I→Prop}
    [DecidableRel E] (sy : Symmetric E) (ir : Irreflexive E) (tf : TriangleFree E) {w : V I}
    (hw : capacities w) (bcl : R4Rounding.LargeCut (2/47))
    (low : DensityCut (Set.Iio (2486/10000)) (1/25)) (high : DensityCut (Set.Ioi (3197/10000)) (1/25))
    (book : ℕ→Option CertifiedBox) (tape : String) (accepted : checkIndex book tape=true) :
    beta (matrixOf E) w < (49/2000:ℝ)-1/2^7000000 := by
  cases h : readForest tape with
  | none => simp [checkIndex,h] at accepted
  | some p =>
    have pass : p.1.matchIndex book (forestRoot false)=true ∧ p.2.matchIndex book (forestRoot true)=true := by
      simpa only [checkIndex,h,Bool.and_eq_true] using accepted
    let tree (b : Bool) := (if b then p.2 else p.1).partition (forestRoot b)
    have floor : (4899/200000:ℚ)≤shiftedTarget :=
      (by norm_num [bandBottom] : (4899/200000:ℚ)≤bandBottom).trans shifted_in_band.1
    have large : beta (matrixOf E) w < (shiftedTarget:ℝ) := by
      apply mixed_forest_closed_simplex sy ir tf hw bcl low high
        (by simpa only [Rat.cast_div,Rat.cast_ofNat] using (Rat.cast_le.mpr floor : ((4899/200000:ℚ):ℝ)≤shiftedTarget)) tree
      intro b
      cases b
      · exact index_sound _ _ _ pass.1 shifted_in_band.1 shifted_in_band.2
      · exact index_sound _ _ _ pass.2 shifted_in_band.1 shifted_in_band.2
    simpa only [shiftedTarget,Rat.cast_sub,Rat.cast_div,Rat.cast_pow,Rat.cast_one,Rat.cast_ofNat] using large

end SparseHalfSuite.Cuts.Archive
#print axioms SparseHalfSuite.Cuts.Archive.index_sound
#print axioms SparseHalfSuite.Cuts.Archive.indexed_margin
