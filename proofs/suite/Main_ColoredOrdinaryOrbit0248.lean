import Main_ColoredPrimaryBatches
namespace SparseHalfSuite.ColoredCuts.FlagEncoder
theorem ordinary_computed_0248 : columnBlock IntegerLedger.plainColumns primaryBatched 248 36=true := by native_decide
theorem ordinary_0248 : primaryBlock 248 36=true := by rw [←batched_plain_blocks];exact ordinary_computed_0248
end SparseHalfSuite.ColoredCuts.FlagEncoder
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.ordinary_computed_0248
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.ordinary_0248
