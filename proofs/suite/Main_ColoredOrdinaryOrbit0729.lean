import Main_ColoredPrimaryBatches
namespace SparseHalfSuite.ColoredCuts.FlagEncoder
theorem ordinary_computed_0729 : columnBlock IntegerLedger.plainColumns primaryBatched 729 20=true := by native_decide
theorem ordinary_0729 : primaryBlock 729 20=true := by rw [←batched_plain_blocks];exact ordinary_computed_0729
end SparseHalfSuite.ColoredCuts.FlagEncoder
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.ordinary_computed_0729
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.ordinary_0729
