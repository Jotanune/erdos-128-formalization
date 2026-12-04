import Main_ColoredPrimaryBatches
namespace SparseHalfSuite.ColoredCuts.FlagEncoder
theorem ordinary_computed_0000 : columnBlock IntegerLedger.plainColumns primaryBatched 0 1=true := by native_decide
theorem ordinary_0000 : primaryBlock 0 1=true := by rw [←batched_plain_blocks];exact ordinary_computed_0000
end SparseHalfSuite.ColoredCuts.FlagEncoder
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.ordinary_computed_0000
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.ordinary_0000
