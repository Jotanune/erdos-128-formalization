import Main_ColoredPrimaryBatches
namespace SparseHalfSuite.ColoredCuts.FlagEncoder
theorem ordinary_computed_0210 : columnBlock IntegerLedger.plainColumns primaryBatched 210 38=true := by native_decide
theorem ordinary_0210 : primaryBlock 210 38=true := by rw [←batched_plain_blocks];exact ordinary_computed_0210
end SparseHalfSuite.ColoredCuts.FlagEncoder
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.ordinary_computed_0210
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.ordinary_0210
