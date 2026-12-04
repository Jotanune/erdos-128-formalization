import Main_ColoredPrimaryBatches
namespace SparseHalfSuite.ColoredCuts.FlagEncoder
theorem ordinary_computed_0562 : columnBlock IntegerLedger.plainColumns primaryBatched 562 36=true := by native_decide
theorem ordinary_0562 : primaryBlock 562 36=true := by rw [←batched_plain_blocks];exact ordinary_computed_0562
end SparseHalfSuite.ColoredCuts.FlagEncoder
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.ordinary_computed_0562
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.ordinary_0562
