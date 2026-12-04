import Main_ColoredPrimaryBatches
namespace SparseHalfSuite.ColoredCuts.FlagEncoder
theorem ordinary_computed_0544 : columnBlock IntegerLedger.plainColumns primaryBatched 544 18=true := by native_decide
theorem ordinary_0544 : primaryBlock 544 18=true := by rw [←batched_plain_blocks];exact ordinary_computed_0544
end SparseHalfSuite.ColoredCuts.FlagEncoder
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.ordinary_computed_0544
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.ordinary_0544
