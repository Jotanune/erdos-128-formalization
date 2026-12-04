import Main_ColoredPrimaryBatches
namespace SparseHalfSuite.ColoredCuts.FlagEncoder
theorem ordinary_computed_0315 : columnBlock IntegerLedger.plainColumns primaryBatched 315 28=true := by native_decide
theorem ordinary_0315 : primaryBlock 315 28=true := by rw [←batched_plain_blocks];exact ordinary_computed_0315
end SparseHalfSuite.ColoredCuts.FlagEncoder
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.ordinary_computed_0315
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.ordinary_0315
