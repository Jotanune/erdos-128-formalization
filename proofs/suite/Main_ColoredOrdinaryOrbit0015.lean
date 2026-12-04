import Main_ColoredPrimaryBatches
namespace SparseHalfSuite.ColoredCuts.FlagEncoder
theorem ordinary_computed_0015 : columnBlock IntegerLedger.plainColumns primaryBatched 15 16=true := by native_decide
theorem ordinary_0015 : primaryBlock 15 16=true := by rw [←batched_plain_blocks];exact ordinary_computed_0015
end SparseHalfSuite.ColoredCuts.FlagEncoder
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.ordinary_computed_0015
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.ordinary_0015
