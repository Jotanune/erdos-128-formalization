import Main_ColoredPrimaryBatches
namespace SparseHalfSuite.ColoredCuts.FlagEncoder
theorem ordinary_computed_0915 : columnBlock IntegerLedger.plainColumns primaryBatched 915 53=true := by native_decide
theorem ordinary_0915 : primaryBlock 915 53=true := by rw [←batched_plain_blocks];exact ordinary_computed_0915
end SparseHalfSuite.ColoredCuts.FlagEncoder
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.ordinary_computed_0915
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.ordinary_0915
