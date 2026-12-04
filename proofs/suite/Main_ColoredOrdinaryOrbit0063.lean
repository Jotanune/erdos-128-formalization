import Main_ColoredPrimaryBatches
namespace SparseHalfSuite.ColoredCuts.FlagEncoder
theorem ordinary_computed_0063 : columnBlock IntegerLedger.plainColumns primaryBatched 63 64=true := by native_decide
theorem ordinary_0063 : primaryBlock 63 64=true := by rw [←batched_plain_blocks];exact ordinary_computed_0063
end SparseHalfSuite.ColoredCuts.FlagEncoder
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.ordinary_computed_0063
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.ordinary_0063
