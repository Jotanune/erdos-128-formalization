import Main_ForestArchiveCohort
import Main_ForestMaskBaseline
import Main_ForestMaskDirect068_000
import Main_ForestMaskCorFirst090_000
import Main_ForestMaskSplit123_000
import Main_ForestMaskCommon004_001
import Main_ForestMaskCommon004_000
import Main_ForestMaskDense008_003
import Main_ForestMaskDense008_002
import Main_ForestMaskDense008_000
import Main_ForestMaskCommon004_002
import Main_ForestMaskDense008_001
import Main_ForestMaskSupplement001_000
import Main_ForestMaskCorSecond004_000
import Main_ForestMaskCommon004_003
import Main_ForestMaskCorThird003_000
import Main_ForestMaskLast010_000
import Main_ForestMaskLast010_001
import Main_ForestMaskLast010_002
import Main_ForestMaskEarly012_000
namespace SparseHalfSuite.Cuts.Archive.Historical.Entire
open Forest Minimum PathStructure DegreeReduction FiniteRows
def allBooks : UpperCover Historical.tape := (UpperCover.combine (UpperCover.combine (UpperCover.combine (UpperCover.combine SparseHalfSuite.Cuts.Archive.Historical.MaskBaseline.cover SparseHalfSuite.Cuts.Archive.Historical.MaskDirect068_000.cover) (UpperCover.combine SparseHalfSuite.Cuts.Archive.Historical.MaskCorFirst090_000.cover SparseHalfSuite.Cuts.Archive.Historical.MaskSplit123_000.cover)) (UpperCover.combine (UpperCover.combine SparseHalfSuite.Cuts.Archive.Historical.MaskCommon004_001.cover SparseHalfSuite.Cuts.Archive.Historical.MaskCommon004_000.cover) (UpperCover.combine SparseHalfSuite.Cuts.Archive.Historical.MaskDense008_003.cover (UpperCover.combine SparseHalfSuite.Cuts.Archive.Historical.MaskDense008_002.cover SparseHalfSuite.Cuts.Archive.Historical.MaskDense008_000.cover)))) (UpperCover.combine (UpperCover.combine (UpperCover.combine SparseHalfSuite.Cuts.Archive.Historical.MaskCommon004_002.cover SparseHalfSuite.Cuts.Archive.Historical.MaskDense008_001.cover) (UpperCover.combine SparseHalfSuite.Cuts.Archive.Historical.MaskSupplement001_000.cover (UpperCover.combine SparseHalfSuite.Cuts.Archive.Historical.MaskCorSecond004_000.cover SparseHalfSuite.Cuts.Archive.Historical.MaskCommon004_003.cover))) (UpperCover.combine (UpperCover.combine SparseHalfSuite.Cuts.Archive.Historical.MaskCorThird003_000.cover SparseHalfSuite.Cuts.Archive.Historical.MaskLast010_000.cover) (UpperCover.combine SparseHalfSuite.Cuts.Archive.Historical.MaskLast010_001.cover (UpperCover.combine SparseHalfSuite.Cuts.Archive.Historical.MaskLast010_002.cover SparseHalfSuite.Cuts.Archive.Historical.MaskEarly012_000.cover)))))
theorem full : allBooks.full=true:=by native_decide
theorem universal {I : Type} [Fintype I] [DecidableEq I] {E : I→I→Prop} [DecidableRel E]
    (sy : Symmetric E) (ir : Irreflexive E) (tf : TriangleFree E) {w : R3Spectral.V I}
    (hw : capacities w) (bcl : R4Rounding.LargeCut (2/47))
    (low : DensityCut (Set.Iio (2486/10000)) (1/25)) (high : DensityCut (Set.Ioi (3197/10000)) (1/25)) :
    beta (matrixOf E) w < (49/2000:ℝ)-1/2^7000000 :=
  historical_margin sy ir tf hw bcl low high allBooks full
theorem nominal {I : Type} [Fintype I] [DecidableEq I] {E : I→I→Prop} [DecidableRel E]
    (sy : Symmetric E) (ir : Irreflexive E) (tf : TriangleFree E) {w : R3Spectral.V I}
    (hw : capacities w) (bcl : R4Rounding.LargeCut (2/47))
    (low : DensityCut (Set.Iio (2486/10000)) (1/25)) (high : DensityCut (Set.Ioi (3197/10000)) (1/25)) :
    beta (matrixOf E) w < (49/2000:ℝ) :=
  (universal sy ir tf hw bcl low high).trans (sub_lt_self _ (one_div_pos.mpr (pow_pos (by norm_num : (0:ℝ)<2) _)))
end SparseHalfSuite.Cuts.Archive.Historical.Entire
#print axioms SparseHalfSuite.Cuts.Archive.Historical.Entire.full
#print axioms SparseHalfSuite.Cuts.Archive.Historical.Entire.universal
#print axioms SparseHalfSuite.Cuts.Archive.Historical.Entire.nominal
