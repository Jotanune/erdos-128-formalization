import Main_ColoredPrimaryBatches
namespace SparseHalfSuite.ColoredCuts.FlagEncoder
theorem ordinary_computed_0003 : columnBlock IntegerLedger.plainColumns primaryBatched 3 4=true := by native_decide
theorem ordinary_0003 : primaryBlock 3 4=true := by rw [←batched_plain_blocks];exact ordinary_computed_0003
end SparseHalfSuite.ColoredCuts.FlagEncoder
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.ordinary_computed_0003
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.ordinary_0003
