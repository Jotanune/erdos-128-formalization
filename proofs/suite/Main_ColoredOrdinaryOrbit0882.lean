import Main_ColoredPrimaryBatches
namespace SparseHalfSuite.ColoredCuts.FlagEncoder
theorem ordinary_computed_0882 : columnBlock IntegerLedger.plainColumns primaryBatched 882 33=true := by native_decide
theorem ordinary_0882 : primaryBlock 882 33=true := by rw [←batched_plain_blocks];exact ordinary_computed_0882
end SparseHalfSuite.ColoredCuts.FlagEncoder
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.ordinary_computed_0882
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.ordinary_0882
