import Main_ColoredPrimaryBatches
namespace SparseHalfSuite.ColoredCuts.FlagEncoder
theorem ordinary_computed_0598 : columnBlock IntegerLedger.plainColumns primaryBatched 598 20=true := by native_decide
theorem ordinary_0598 : primaryBlock 598 20=true := by rw [←batched_plain_blocks];exact ordinary_computed_0598
end SparseHalfSuite.ColoredCuts.FlagEncoder
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.ordinary_computed_0598
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.ordinary_0598
