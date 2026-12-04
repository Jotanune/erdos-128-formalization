import Main_ColoredFamilyTape00
import Main_ColoredFamilyTape04
import Main_ColoredFamilyTape08
import Main_ColoredFamilyTape12
import Main_ColoredFamilyTape16
import Main_ColoredOriginalRegions
namespace SparseHalfSuite.ColoredCuts.FlagEncoder
open IntegerLedger
def assignedPlain : Fin 17→List Formula:=![formulas00_0,formulas01_0,formulas02_0,formulas03_0,formulas04_0,formulas05_0,formulas06_0,formulas07_0,formulas08_0,formulas09_0,formulas10_0,formulas11_0,formulas12_0,formulas13_0,formulas14_0,formulas15_0,formulas16_0]
theorem signed_0 (i:Fin 17):formulaTape i axes0 (assignedPlain i) (archivedPacket i).linearBase=true:=by
  fin_cases i
  · exact original_formulas_00.1
  · exact original_formulas_00.2.2.1
  · exact original_formulas_00.2.2.2.2.1
  · exact original_formulas_00.2.2.2.2.2.2.1
  · exact original_formulas_04.1
  · exact original_formulas_04.2.2.1
  · exact original_formulas_04.2.2.2.2.1
  · exact original_formulas_04.2.2.2.2.2.2.1
  · exact original_formulas_08.1
  · exact original_formulas_08.2.2.1
  · exact original_formulas_08.2.2.2.2.1
  · exact original_formulas_08.2.2.2.2.2.2.1
  · exact original_formulas_12.1
  · exact original_formulas_12.2.2.1
  · exact original_formulas_12.2.2.2.2.1
  · exact original_formulas_12.2.2.2.2.2.2.1
  · exact original_formulas_16.1
theorem signed_1 (i:Fin 17):formulaTape i axes1 (assignedMarks i) (archivedPacket i).linearMarked=true:=by
  fin_cases i
  · exact original_formulas_00.2.1
  · exact original_formulas_00.2.2.2.1
  · exact original_formulas_00.2.2.2.2.2.1
  · exact original_formulas_00.2.2.2.2.2.2.2
  · exact original_formulas_04.2.1
  · exact original_formulas_04.2.2.2.1
  · exact original_formulas_04.2.2.2.2.2.1
  · exact original_formulas_04.2.2.2.2.2.2.2
  · exact original_formulas_08.2.1
  · exact original_formulas_08.2.2.2.1
  · exact original_formulas_08.2.2.2.2.2.1
  · exact original_formulas_08.2.2.2.2.2.2.2
  · exact original_formulas_12.2.1
  · exact original_formulas_12.2.2.2.1
  · exact original_formulas_12.2.2.2.2.2.1
  · exact original_formulas_12.2.2.2.2.2.2.2
  · exact original_formulas_16.2
theorem packet_geometry (i:Fin 17):
    (archivedPacket i).plain=plainColumns ∧ (archivedPacket i).marked=markedColumns ∧
    (archivedPacket i).tables=lowerTables ∧ (archivedPacket i).nBase=23715 ∧ (archivedPacket i).nMark=25 ∧
    0<(archivedPacket i).uBase ∧ 0<(archivedPacket i).uMark:=by
  fin_cases i <;> exact ⟨rfl,rfl,rfl,rfl,rfl,by decide,by decide⟩
end SparseHalfSuite.ColoredCuts.FlagEncoder
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.signed_0
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.signed_1
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.packet_geometry
