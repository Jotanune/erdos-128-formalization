import Rigidity_Tetra13Frame
import Rigidity_TetraDecision
open SparseHalfSuite.ChvatalModel.Tetra
namespace SparseHalfSuite.ChvatalModel.Supports.Tet13

def corners_r0 : Fin 4→Fin 15→ℚ := halfSplitQ 2 3 root
def corners_r1 : Fin 4→Fin 15→ℚ := halfSplitQ 3 2 root
def corners_r00 : Fin 4→Fin 15→ℚ := halfSplitQ 1 3 corners_r0
def corners_r01 : Fin 4→Fin 15→ℚ := halfSplitQ 3 1 corners_r0
def corners_r10 : Fin 4→Fin 15→ℚ := halfSplitQ 1 2 corners_r1
def corners_r11 : Fin 4→Fin 15→ℚ := halfSplitQ 2 1 corners_r1
def corners_r000 : Fin 4→Fin 15→ℚ := halfSplitQ 0 3 corners_r00
def corners_r001 : Fin 4→Fin 15→ℚ := halfSplitQ 3 0 corners_r00
def corners_r010 : Fin 4→Fin 15→ℚ := halfSplitQ 0 1 corners_r01
def corners_r011 : Fin 4→Fin 15→ℚ := halfSplitQ 1 0 corners_r01
def corners_r100 : Fin 4→Fin 15→ℚ := halfSplitQ 0 2 corners_r10
def corners_r101 : Fin 4→Fin 15→ℚ := halfSplitQ 2 0 corners_r10
def corners_r110 : Fin 4→Fin 15→ℚ := halfSplitQ 0 1 corners_r11
def corners_r111 : Fin 4→Fin 15→ℚ := halfSplitQ 1 0 corners_r11
def corners_r0000 : Fin 4→Fin 15→ℚ := halfSplitQ 2 3 corners_r000
def corners_r0001 : Fin 4→Fin 15→ℚ := halfSplitQ 3 2 corners_r000
def corners_r0010 : Fin 4→Fin 15→ℚ := halfSplitQ 0 2 corners_r001
def corners_r0011 : Fin 4→Fin 15→ℚ := halfSplitQ 2 0 corners_r001
def corners_r0110 : Fin 4→Fin 15→ℚ := halfSplitQ 0 3 corners_r011
def corners_r0111 : Fin 4→Fin 15→ℚ := halfSplitQ 3 0 corners_r011
def corners_r1000 : Fin 4→Fin 15→ℚ := halfSplitQ 2 3 corners_r100
def corners_r1001 : Fin 4→Fin 15→ℚ := halfSplitQ 3 2 corners_r100
def corners_r1010 : Fin 4→Fin 15→ℚ := halfSplitQ 0 3 corners_r101
def corners_r1011 : Fin 4→Fin 15→ℚ := halfSplitQ 3 0 corners_r101
def corners_r1110 : Fin 4→Fin 15→ℚ := halfSplitQ 0 3 corners_r111
def corners_r1111 : Fin 4→Fin 15→ℚ := halfSplitQ 3 0 corners_r111
def corners_r00000 : Fin 4→Fin 15→ℚ := halfSplitQ 1 3 corners_r0000
def corners_r00001 : Fin 4→Fin 15→ℚ := halfSplitQ 3 1 corners_r0000
def corners_r00010 : Fin 4→Fin 15→ℚ := halfSplitQ 1 2 corners_r0001
def corners_r00011 : Fin 4→Fin 15→ℚ := halfSplitQ 2 1 corners_r0001
def corners_r00100 : Fin 4→Fin 15→ℚ := halfSplitQ 0 1 corners_r0010
def corners_r00101 : Fin 4→Fin 15→ℚ := halfSplitQ 1 0 corners_r0010
def corners_r01100 : Fin 4→Fin 15→ℚ := halfSplitQ 1 2 corners_r0110
def corners_r01101 : Fin 4→Fin 15→ℚ := halfSplitQ 2 1 corners_r0110
def corners_r10110 : Fin 4→Fin 15→ℚ := halfSplitQ 0 1 corners_r1011
def corners_r10111 : Fin 4→Fin 15→ℚ := halfSplitQ 1 0 corners_r1011
def corners_r11110 : Fin 4→Fin 15→ℚ := halfSplitQ 0 2 corners_r1111
def corners_r11111 : Fin 4→Fin 15→ℚ := halfSplitQ 2 0 corners_r1111
def corners_r000110 : Fin 4→Fin 15→ℚ := halfSplitQ 0 1 corners_r00011
def corners_r000111 : Fin 4→Fin 15→ℚ := halfSplitQ 1 0 corners_r00011
def corners_r001000 : Fin 4→Fin 15→ℚ := halfSplitQ 2 3 corners_r00100
def corners_r001001 : Fin 4→Fin 15→ℚ := halfSplitQ 3 2 corners_r00100
def corners_r111100 : Fin 4→Fin 15→ℚ := halfSplitQ 2 3 corners_r11110
def corners_r111101 : Fin 4→Fin 15→ℚ := halfSplitQ 3 2 corners_r11110
def corners_r0001110 : Fin 4→Fin 15→ℚ := halfSplitQ 0 3 corners_r000111
def corners_r0001111 : Fin 4→Fin 15→ℚ := halfSplitQ 3 0 corners_r000111
def corners_r1111010 : Fin 4→Fin 15→ℚ := halfSplitQ 1 2 corners_r111101
def corners_r1111011 : Fin 4→Fin 15→ℚ := halfSplitQ 2 1 corners_r111101
def corners_r11110110 : Fin 4→Fin 15→ℚ := halfSplitQ 1 3 corners_r1111011
def corners_r11110111 : Fin 4→Fin 15→ℚ := halfSplitQ 3 1 corners_r1111011

theorem root_normalized : ∀ i,(∑ j,root i j)=1 := by decide +kernel

end SparseHalfSuite.ChvatalModel.Supports.Tet13
#print axioms SparseHalfSuite.ChvatalModel.Supports.Tet13.root_normalized
