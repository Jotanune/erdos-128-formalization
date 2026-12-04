import Main_ColoredPrimaryBatches
namespace SparseHalfSuite.ColoredCuts.FlagEncoder
theorem ordinary_computed_0647 : columnBlock IntegerLedger.plainColumns primaryBatched 647 21=true := by native_decide
theorem ordinary_0647 : primaryBlock 647 21=true := by rw [←batched_plain_blocks];exact ordinary_computed_0647
end SparseHalfSuite.ColoredCuts.FlagEncoder
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.ordinary_computed_0647
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.ordinary_0647
