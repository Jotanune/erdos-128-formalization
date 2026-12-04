import Main_ColoredPrimaryBatches
namespace SparseHalfSuite.ColoredCuts.FlagEncoder
theorem ordinary_computed_0699 : columnBlock IntegerLedger.plainColumns primaryBatched 699 30=true := by native_decide
theorem ordinary_0699 : primaryBlock 699 30=true := by rw [←batched_plain_blocks];exact ordinary_computed_0699
end SparseHalfSuite.ColoredCuts.FlagEncoder
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.ordinary_computed_0699
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.ordinary_0699
