import Main_ColoredFrozenFrontier
import Main_ColoredBoxes01
import Main_ColoredBoxes02
import Main_ColoredBoxes03
import Main_ColoredBoxes04
import Main_ColoredBoxes05
import Main_ColoredBoxes06
import Main_ColoredBoxes07
import Main_ColoredBoxes08
import Main_ColoredBoxes09
import Main_ColoredBoxes10
import Main_ColoredBoxes11
import Main_ColoredBoxes12
import Main_ColoredBoxes13
import Main_ColoredBoxes14
import Main_ColoredBoxes15
open Finset R3Spectral
namespace SparseHalfSuite.ColoredCuts.FlagEncoder
open Cuts Minimum MaskCode PentagonGluing DegreeReduction
set_option maxRecDepth 8192
variable {I:Type} [Fintype I] [DecidableEq I] {E:I→I→Prop} [DecidableRel E]
variable {S:Finset I} {w:V I} {x z L:ℝ}
def allocated01:List WindowBox:=Group01.cells00 ++ Group01.cells01 ++ Group01.cells02 ++ Group01.cells03 ++ Group01.cells04 ++ Group01.cells05 ++ Group01.cells06 ++ Group01.cells07 ++ Group01.cells08 ++ Group01.cells09 ++ Group01.cells10
theorem allocated01_covers : allocated01.all (fun c=>boxCover c Group01.parent)=true:=by
  simp only [allocated01,List.all_append,Group01.cells00_included,Group01.cells01_included,Group01.cells02_included,Group01.cells03_included,Group01.cells04_included,Group01.cells05_included,Group01.cells06_included,Group01.cells07_included,Group01.cells08_included,Group01.cells09_included,Group01.cells10_included,Bool.and_self]
def allocated02:List WindowBox:=Group02.cells00 ++ Group02.cells01 ++ Group02.cells02 ++ Group02.cells03 ++ Group02.cells04 ++ Group02.cells05 ++ Group02.cells06 ++ Group02.cells07 ++ Group02.cells08 ++ Group02.cells09 ++ Group02.cells10 ++ Group02.cells11 ++ Group02.cells12 ++ Group02.cells13 ++ Group02.cells14 ++ Group02.cells15 ++ Group02.cells16
theorem allocated02_covers : allocated02.all (fun c=>boxCover c Group02.parent)=true:=by
  simp only [allocated02,List.all_append,Group02.cells00_included,Group02.cells01_included,Group02.cells02_included,Group02.cells03_included,Group02.cells04_included,Group02.cells05_included,Group02.cells06_included,Group02.cells07_included,Group02.cells08_included,Group02.cells09_included,Group02.cells10_included,Group02.cells11_included,Group02.cells12_included,Group02.cells13_included,Group02.cells14_included,Group02.cells15_included,Group02.cells16_included,Bool.and_self]
def allocated03:List WindowBox:=Group03.cells00 ++ Group03.cells01
theorem allocated03_covers : allocated03.all (fun c=>boxCover c Group03.parent)=true:=by
  simp only [allocated03,List.all_append,Group03.cells00_included,Group03.cells01_included,Bool.and_self]
def allocated04:List WindowBox:=Group04.cells00
theorem allocated04_covers : allocated04.all (fun c=>boxCover c Group04.parent)=true:=by
  simp only [allocated04,List.all_append,Group04.cells00_included,Bool.and_self]
def allocated05:List WindowBox:=Group05.cells00
theorem allocated05_covers : allocated05.all (fun c=>boxCover c Group05.parent)=true:=by
  simp only [allocated05,List.all_append,Group05.cells00_included,Bool.and_self]
def allocated06:List WindowBox:=Group06.cells00
theorem allocated06_covers : allocated06.all (fun c=>boxCover c Group06.parent)=true:=by
  simp only [allocated06,List.all_append,Group06.cells00_included,Bool.and_self]
def allocated07:List WindowBox:=Group07.cells00 ++ Group07.cells01
theorem allocated07_covers : allocated07.all (fun c=>boxCover c Group07.parent)=true:=by
  simp only [allocated07,List.all_append,Group07.cells00_included,Group07.cells01_included,Bool.and_self]
def allocated08:List WindowBox:=Group08.cells00
theorem allocated08_covers : allocated08.all (fun c=>boxCover c Group08.parent)=true:=by
  simp only [allocated08,List.all_append,Group08.cells00_included,Bool.and_self]
def allocated09:List WindowBox:=Group09.cells00 ++ Group09.cells01
theorem allocated09_covers : allocated09.all (fun c=>boxCover c Group09.parent)=true:=by
  simp only [allocated09,List.all_append,Group09.cells00_included,Group09.cells01_included,Bool.and_self]
def allocated10:List WindowBox:=Group10.cells00
theorem allocated10_covers : allocated10.all (fun c=>boxCover c Group10.parent)=true:=by
  simp only [allocated10,List.all_append,Group10.cells00_included,Bool.and_self]
def allocated11:List WindowBox:=Group11.cells00
theorem allocated11_covers : allocated11.all (fun c=>boxCover c Group11.parent)=true:=by
  simp only [allocated11,List.all_append,Group11.cells00_included,Bool.and_self]
def allocated12:List WindowBox:=Group12.cells00
theorem allocated12_covers : allocated12.all (fun c=>boxCover c Group12.parent)=true:=by
  simp only [allocated12,List.all_append,Group12.cells00_included,Bool.and_self]
def allocated13:List WindowBox:=Group13.cells00
theorem allocated13_covers : allocated13.all (fun c=>boxCover c Group13.parent)=true:=by
  simp only [allocated13,List.all_append,Group13.cells00_included,Bool.and_self]
def allocated14:List WindowBox:=Group14.cells00
theorem allocated14_covers : allocated14.all (fun c=>boxCover c Group14.parent)=true:=by
  simp only [allocated14,List.all_append,Group14.cells00_included,Bool.and_self]
def allocated15:List WindowBox:=Group15.cells00
theorem allocated15_covers : allocated15.all (fun c=>boxCover c Group15.parent)=true:=by
  simp only [allocated15,List.all_append,Group15.cells00_included,Bool.and_self]
def allocatedCells:Fin 15→List WindowBox:=![allocated01,allocated02,allocated03,allocated04,allocated05,allocated06,allocated07,allocated08,allocated09,allocated10,allocated11,allocated12,allocated13,allocated14,allocated15]
def allocatedParent:Fin 15→WindowBox:=![Group01.parent,Group02.parent,Group03.parent,Group04.parent,Group05.parent,Group06.parent,Group07.parent,Group08.parent,Group09.parent,Group10.parent,Group11.parent,Group12.parent,Group13.parent,Group14.parent,Group15.parent]
theorem allocated_covers (g:Fin 15): (allocatedCells g).all (fun c=>boxCover c (allocatedParent g))=true:=by
  fin_cases g
  · exact allocated01_covers
  · exact allocated02_covers
  · exact allocated03_covers
  · exact allocated04_covers
  · exact allocated05_covers
  · exact allocated06_covers
  · exact allocated07_covers
  · exact allocated08_covers
  · exact allocated09_covers
  · exact allocated10_covers
  · exact allocated11_covers
  · exact allocated12_covers
  · exact allocated13_covers
  · exact allocated14_covers
  · exact allocated15_covers
def allocatedSmall:Fin 15→Fin 17:=![3,1,14,13,15,16,10,7,12,6,8,11,9,4,5]
def allocatedLarge:Fin 15→Fin 17:=![2,0,14,13,15,16,10,7,12,6,8,11,9,4,5]
theorem physical_allocations (g:Fin 15):
  (gateRegion (allocatedParent g)=originalRegions (allocatedSmall g) ∧
    ((assignedBranch (allocatedSmall g))=.either ∨ (assignedBranch (allocatedSmall g))=.small)) ∧
  (gateRegion (allocatedParent g)=originalRegions (allocatedLarge g) ∧
    ((assignedBranch (allocatedLarge g))=.either ∨ (assignedBranch (allocatedLarge g))=.large)):=by
  fin_cases g <;> decide +kernel
theorem allocate_original (h:FrontierPoint E S w x z L) (g:Fin 15) (leaf:WindowBox)
    (member:leaf∈allocatedCells g) (point:inWindow (coord4 x z (insideCost (matrixOf E) w S) L) leaf):
    ∃ i:Fin 17,CutInstance i E S w x z L:=by
  have hbox:=covers_points (List.all_eq_true.mp (allocated_covers g) leaf member) point
  obtain ⟨⟨sm,bs⟩,⟨lg,bl⟩⟩:=physical_allocations g
  rcases le_total (value w (majorityMark (matrixOf E) w S)) (1/2-value w S) with a|b
  · refine ⟨allocatedSmall g,h.attach _ sm hbox ?_⟩; rcases bs with u|u <;> rw [u]
    · trivial
    · exact a
  · refine ⟨allocatedLarge g,h.attach _ lg hbox ?_⟩; rcases bl with u|u <;> rw [u]
    · trivial
    · exact b
end SparseHalfSuite.ColoredCuts.FlagEncoder
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.allocated01_covers
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.allocated02_covers
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.allocated03_covers
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.allocated04_covers
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.allocated05_covers
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.allocated06_covers
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.allocated07_covers
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.allocated08_covers
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.allocated09_covers
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.allocated10_covers
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.allocated11_covers
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.allocated12_covers
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.allocated13_covers
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.allocated14_covers
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.allocated15_covers
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.allocated_covers
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.physical_allocations
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.allocate_original
