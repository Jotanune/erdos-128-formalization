import Main_ColoredPrimaryBatches
namespace SparseHalfSuite.ColoredCuts.FlagEncoder
theorem ordinary_computed_0668 : columnBlock IntegerLedger.plainColumns primaryBatched 668 16=true := by native_decide
theorem ordinary_0668 : primaryBlock 668 16=true := by rw [←batched_plain_blocks];exact ordinary_computed_0668
end SparseHalfSuite.ColoredCuts.FlagEncoder
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.ordinary_computed_0668
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.ordinary_0668
