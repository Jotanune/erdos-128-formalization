import Main_ColoredPrimaryBatches
namespace SparseHalfSuite.ColoredCuts.FlagEncoder
theorem ordinary_computed_0284 : columnBlock IntegerLedger.plainColumns primaryBatched 284 31=true := by native_decide
theorem ordinary_0284 : primaryBlock 284 31=true := by rw [←batched_plain_blocks];exact ordinary_computed_0284
end SparseHalfSuite.ColoredCuts.FlagEncoder
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.ordinary_computed_0284
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.ordinary_0284
