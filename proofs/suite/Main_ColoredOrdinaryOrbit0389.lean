import Main_ColoredPrimaryBatches
namespace SparseHalfSuite.ColoredCuts.FlagEncoder
theorem ordinary_computed_0389 : columnBlock IntegerLedger.plainColumns primaryBatched 389 44=true := by native_decide
theorem ordinary_0389 : primaryBlock 389 44=true := by rw [←batched_plain_blocks];exact ordinary_computed_0389
end SparseHalfSuite.ColoredCuts.FlagEncoder
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.ordinary_computed_0389
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.ordinary_0389
