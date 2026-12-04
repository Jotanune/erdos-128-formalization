import Main_ColoredPrimaryBatches
namespace SparseHalfSuite.ColoredCuts.FlagEncoder
theorem ordinary_computed_0527 : columnBlock IntegerLedger.plainColumns primaryBatched 527 17=true := by native_decide
theorem ordinary_0527 : primaryBlock 527 17=true := by rw [←batched_plain_blocks];exact ordinary_computed_0527
end SparseHalfSuite.ColoredCuts.FlagEncoder
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.ordinary_computed_0527
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.ordinary_0527
