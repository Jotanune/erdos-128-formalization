import Main_ColoredPrimaryBatches
namespace SparseHalfSuite.ColoredCuts.FlagEncoder
theorem ordinary_computed_0031 : columnBlock IntegerLedger.plainColumns primaryBatched 31 32=true := by native_decide
theorem ordinary_0031 : primaryBlock 31 32=true := by rw [←batched_plain_blocks];exact ordinary_computed_0031
end SparseHalfSuite.ColoredCuts.FlagEncoder
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.ordinary_computed_0031
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.ordinary_0031
