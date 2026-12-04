import Main_ColoredPrimaryBatches
namespace SparseHalfSuite.ColoredCuts.FlagEncoder
theorem ordinary_computed_0835 : columnBlock IntegerLedger.plainColumns primaryBatched 835 47=true := by native_decide
theorem ordinary_0835 : primaryBlock 835 47=true := by rw [←batched_plain_blocks];exact ordinary_computed_0835
end SparseHalfSuite.ColoredCuts.FlagEncoder
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.ordinary_computed_0835
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.ordinary_0835
