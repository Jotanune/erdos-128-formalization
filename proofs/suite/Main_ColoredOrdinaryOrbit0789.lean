import Main_ColoredPrimaryBatches
namespace SparseHalfSuite.ColoredCuts.FlagEncoder
theorem ordinary_computed_0789 : columnBlock IntegerLedger.plainColumns primaryBatched 789 46=true := by native_decide
theorem ordinary_0789 : primaryBlock 789 46=true := by rw [←batched_plain_blocks];exact ordinary_computed_0789
end SparseHalfSuite.ColoredCuts.FlagEncoder
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.ordinary_computed_0789
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.ordinary_0789
