import Main_ColoredPrimaryBatches
namespace SparseHalfSuite.ColoredCuts.FlagEncoder
theorem ordinary_computed_0178 : columnBlock IntegerLedger.plainColumns primaryBatched 178 32=true := by native_decide
theorem ordinary_0178 : primaryBlock 178 32=true := by rw [←batched_plain_blocks];exact ordinary_computed_0178
end SparseHalfSuite.ColoredCuts.FlagEncoder
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.ordinary_computed_0178
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.ordinary_0178
