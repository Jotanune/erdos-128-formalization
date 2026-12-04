import Main_ColoredPrimaryBatches
namespace SparseHalfSuite.ColoredCuts.FlagEncoder
theorem ordinary_computed_1019 : columnBlock IntegerLedger.plainColumns primaryBatched 1019 12=true := by native_decide
theorem ordinary_1019 : primaryBlock 1019 12=true := by rw [←batched_plain_blocks];exact ordinary_computed_1019
end SparseHalfSuite.ColoredCuts.FlagEncoder
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.ordinary_computed_1019
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.ordinary_1019
