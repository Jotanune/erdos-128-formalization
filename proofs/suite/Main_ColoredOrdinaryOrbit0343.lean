import Main_ColoredPrimaryBatches
namespace SparseHalfSuite.ColoredCuts.FlagEncoder
theorem ordinary_computed_0343 : columnBlock IntegerLedger.plainColumns primaryBatched 343 24=true := by native_decide
theorem ordinary_0343 : primaryBlock 343 24=true := by rw [←batched_plain_blocks];exact ordinary_computed_0343
end SparseHalfSuite.ColoredCuts.FlagEncoder
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.ordinary_computed_0343
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.ordinary_0343
