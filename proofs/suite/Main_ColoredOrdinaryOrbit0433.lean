import Main_ColoredPrimaryBatches
namespace SparseHalfSuite.ColoredCuts.FlagEncoder
theorem ordinary_computed_0433 : columnBlock IntegerLedger.plainColumns primaryBatched 433 39=true := by native_decide
theorem ordinary_0433 : primaryBlock 433 39=true := by rw [←batched_plain_blocks];exact ordinary_computed_0433
end SparseHalfSuite.ColoredCuts.FlagEncoder
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.ordinary_computed_0433
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.ordinary_0433
