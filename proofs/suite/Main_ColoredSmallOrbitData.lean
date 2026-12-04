import Main_ColoredLower0Batch0000
import Main_ColoredLower0Batch0064
import Main_ColoredLower0Batch0192
import Main_ColoredLower0Batch0448
import Main_ColoredLower0Batch0768
import Main_ColoredLower0Batch1088
import Main_ColoredLower1Batch0000
import Main_ColoredLower1Batch0064
import Main_ColoredLower1Batch0192
import Main_ColoredLower3Batch0000
import Main_ColoredLower3Batch0064
import Main_ColoredLower3Batch0192
namespace SparseHalfSuite.ColoredCuts.FlagEncoder
theorem fields0 : smallTableCheck lower5 (by decide) projectionKinds0 CoreField.num (IntegerLedger.lowerTables[0]?.join)=true :=
  assemble_lower lower5 (by decide) projectionKinds0 CoreField.num (IntegerLedger.lowerTables[0]?.join) [64,128,256,320,320,162] head0
    ⟨lower_0_0000,lower_0_0064,lower_0_0192,lower_0_0448,lower_0_0768,lower_0_1088,True.intro⟩
theorem fields1 : smallTableCheck lower4 (by decide) projectionKinds1 SubcutField.num (IntegerLedger.lowerTables[1]?.join)=true :=
  assemble_lower lower4 (by decide) projectionKinds1 SubcutField.num (IntegerLedger.lowerTables[1]?.join) [64,128,30] head1
    ⟨lower_1_0000,lower_1_0064,lower_1_0192,True.intro⟩
theorem fields3 : smallTableCheck lower4 (by decide) projectionKinds3 SubcutField.num (IntegerLedger.lowerTables[3]?.join)=true :=
  assemble_lower lower4 (by decide) projectionKinds3 SubcutField.num (IntegerLedger.lowerTables[3]?.join) [64,128,30] head3
    ⟨lower_3_0000,lower_3_0064,lower_3_0192,True.intro⟩
theorem fields2 : smallTableCheck lower5 (by decide) projectionKinds2 CoreField.num (IntegerLedger.lowerTables[2]?.join)=true := fields0
end SparseHalfSuite.ColoredCuts.FlagEncoder
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.fields0
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.fields1
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.fields2
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.fields3
