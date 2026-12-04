import Main_ForestArchiveSelected
namespace SparseHalfSuite.Cuts.Archive
open Forest Minimum PathStructure DegreeReduction FiniteRows

def Masked (active : ℕ→Bool) (T : ℚ) (b : Box) (p : Partition ℕ) :=
  AllLeaves (fun cell e=>active e=true→MixedBox (T:ℝ) cell) b p

theorem union_mask (p : Partition ℕ) (b : Box) (a c : ℕ→Bool) (T : ℚ)
    (left : Masked a T b p) (right : Masked c T b p) :
    Masked (fun e=>a e || c e) T b p := by
  induction p generalizing b with
  | leaf e =>
    intro used
    rcases (show a e=true ∨ c e=true by simpa only [Bool.or_eq_true] using used) with h|h
    · exact left h
    · exact right h
  | split j q l r hl hr =>
    exact ⟨hl _ left.1 right.1,hr _ left.2 right.2⟩

/-- A batch is applied on the larger root of the literal two-root archive. -/
structure UpperCover (tape : String) where
  active : ℕ→Bool
  physical : ∀ {l r}, readForest tape=some (l,r) →
    ∀ {T : ℚ}, bandBottom≤T→T≤bandTop→Masked active T (forestRoot true) (r.partition (forestRoot true))

def UpperCover.combine {tape : String} (a b : UpperCover tape) : UpperCover tape :=
  ⟨fun e=>a.active e || b.active e,by
    intro l r h T lo hi
    exact union_mask _ _ _ _ _ (a.physical h lo hi) (b.physical h lo hi)⟩

def Shape.covers (mask : ℕ→Bool) : Shape→Bool
  | .leaf e _=>mask e
  | .split _ l r => l.covers mask && r.covers mask

theorem apply_mask (t : Shape) (b : Box) (mask : ℕ→Bool) (T : ℚ) (pass : t.covers mask=true)
    (physical : Masked mask T b (t.partition b)) :
    AllLeaves (fun cell _=>MixedBox (T:ℝ) cell) b (t.partition b) := by
  induction t generalizing b with
  | leaf e tag=>exact physical pass
  | split j l r hl hr =>
    obtain ⟨lc,rc⟩:=Bool.and_eq_true_iff.mp pass
    exact ⟨hl _ lc physical.1,hr _ rc physical.2⟩

def UpperCover.full {tape : String} (s : UpperCover tape) :=
  match readForest tape with
  | none=>false
  | some (_,r)=>r.covers s.active

theorem assembled_margin {I : Type} [Fintype I] [DecidableEq I] {E : I→I→Prop}
    [DecidableRel E] (sy : Symmetric E) (ir : Irreflexive E) (tf : TriangleFree E) {w : R3Spectral.V I}
    (hw : capacities w) (bcl : R4Rounding.LargeCut (2/47))
    (low : DensityCut (Set.Iio (2486/10000)) (1/25)) (high : DensityCut (Set.Ioi (3197/10000)) (1/25))
    {tape : String} (s : UpperCover tape) (pass : s.full=true)
    (lowerRoot : ∃ l r, readForest tape=some (l,r) ∧
      AllLeaves (fun cell _=>MixedBox (shiftedTarget:ℝ) cell) (forestRoot false) (l.partition (forestRoot false))) :
    beta (matrixOf E) w < (49/2000:ℝ)-1/2^7000000 := by
  obtain ⟨l,r,h,bottom⟩:=lowerRoot
  have top:=apply_mask r (forestRoot true) s.active shiftedTarget
    (by simpa only [UpperCover.full,h] using pass) (s.physical h shifted_in_band.1 shifted_in_band.2)
  let trees : Bool→Partition ℕ := fun b=>if b then r.partition (forestRoot true) else l.partition (forestRoot false)
  have lowerBound : (4899/200000:ℚ)≤shiftedTarget :=
    (by norm_num [bandBottom] : (4899/200000:ℚ)≤bandBottom).trans shifted_in_band.1
  have value : beta (matrixOf E) w < (shiftedTarget:ℝ) := by
    apply mixed_forest_closed_simplex sy ir tf hw bcl low high
      (by simpa only [Rat.cast_div,Rat.cast_ofNat] using (Rat.cast_le.mpr lowerBound : ((4899/200000:ℚ):ℝ)≤shiftedTarget)) trees
    intro b
    cases b
    · exact bottom
    · exact top
  simpa only [shiftedTarget,Rat.cast_sub,Rat.cast_div,Rat.cast_pow,Rat.cast_one,Rat.cast_ofNat] using value
end SparseHalfSuite.Cuts.Archive
#print axioms SparseHalfSuite.Cuts.Archive.union_mask
#print axioms SparseHalfSuite.Cuts.Archive.apply_mask
#print axioms SparseHalfSuite.Cuts.Archive.assembled_margin
