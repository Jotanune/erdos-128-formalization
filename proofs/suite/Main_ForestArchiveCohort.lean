import Main_ForestArchiveUnion
import Main_ForestArchiveLower
namespace SparseHalfSuite.Cuts.Archive
open Forest Minimum PathStructure DegreeReduction FiniteRows

/-- Turn each checked archive traversal into an independently composable cover.
The identity of the root pair in its proof is forced by the literal decoding. -/
def UpperCover.ofIndexed (book : ℕ→Option CertifiedBox) {n : ℕ}
    (pass : upperMeasured Historical.tape book n=true) : UpperCover Historical.tape where
  active := fun e => (book e).isSome
  physical := by
    intro l r decode T lo hi
    obtain ⟨a,b,read,_,_,covered⟩:=measured_upper book Historical.counts pass lo hi
    have same : (a,b)=(l,r):=Option.some.inj (read.symm.trans decode)
    cases same
    exact covered

theorem indexed_mask (book : ℕ→Option CertifiedBox) {n : ℕ}
    (pass : upperMeasured Historical.tape book n=true) (e : ℕ) :
    (UpperCover.ofIndexed book pass).active e=(book e).isSome := rfl
theorem historical_margin {I : Type} [Fintype I] [DecidableEq I] {E : I→I→Prop}
    [DecidableRel E] (sy : Symmetric E) (ir : Irreflexive E) (tf : TriangleFree E) {w : R3Spectral.V I}
    (hw : capacities w) (bcl : R4Rounding.LargeCut (2/47))
    (low : DensityCut (Set.Iio (2486/10000)) (1/25)) (high : DensityCut (Set.Ioi (3197/10000)) (1/25))
    (s : UpperCover Historical.tape) (pass : s.full=true) :
    beta (matrixOf E) w < (49/2000:ℝ)-1/2^7000000 := by
  apply assembled_margin sy ir tf hw bcl low high s pass
  obtain ⟨l,r,h,_,_,covered⟩:=Historical.lower_root shifted_in_band.1 shifted_in_band.2
  exact ⟨l,r,h,covered⟩
end SparseHalfSuite.Cuts.Archive
#print axioms SparseHalfSuite.Cuts.Archive.historical_margin
#print axioms SparseHalfSuite.Cuts.Archive.indexed_mask
