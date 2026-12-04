import Main_ColoredPrimaryBatches
namespace SparseHalfSuite.ColoredCuts.FlagEncoder
theorem ordinary_computed_0158 : columnBlock IntegerLedger.plainColumns primaryBatched 158 20=true := by native_decide
theorem ordinary_0158 : primaryBlock 158 20=true := by rw [←batched_plain_blocks];exact ordinary_computed_0158
end SparseHalfSuite.ColoredCuts.FlagEncoder
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.ordinary_computed_0158
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.ordinary_0158
