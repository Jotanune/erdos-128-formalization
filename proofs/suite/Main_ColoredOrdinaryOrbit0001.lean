import Main_ColoredPrimaryBatches
namespace SparseHalfSuite.ColoredCuts.FlagEncoder
theorem ordinary_computed_0001 : columnBlock IntegerLedger.plainColumns primaryBatched 1 2=true := by native_decide
theorem ordinary_0001 : primaryBlock 1 2=true := by rw [←batched_plain_blocks];exact ordinary_computed_0001
end SparseHalfSuite.ColoredCuts.FlagEncoder
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.ordinary_computed_0001
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.ordinary_0001
