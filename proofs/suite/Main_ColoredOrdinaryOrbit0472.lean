import Main_ColoredPrimaryBatches
namespace SparseHalfSuite.ColoredCuts.FlagEncoder
theorem ordinary_computed_0472 : columnBlock IntegerLedger.plainColumns primaryBatched 472 23=true := by native_decide
theorem ordinary_0472 : primaryBlock 472 23=true := by rw [←batched_plain_blocks];exact ordinary_computed_0472
end SparseHalfSuite.ColoredCuts.FlagEncoder
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.ordinary_computed_0472
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.ordinary_0472
