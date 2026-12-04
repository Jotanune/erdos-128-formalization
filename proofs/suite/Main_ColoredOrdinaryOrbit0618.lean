import Main_ColoredPrimaryBatches
namespace SparseHalfSuite.ColoredCuts.FlagEncoder
theorem ordinary_computed_0618 : columnBlock IntegerLedger.plainColumns primaryBatched 618 29=true := by native_decide
theorem ordinary_0618 : primaryBlock 618 29=true := by rw [←batched_plain_blocks];exact ordinary_computed_0618
end SparseHalfSuite.ColoredCuts.FlagEncoder
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.ordinary_computed_0618
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.ordinary_0618
