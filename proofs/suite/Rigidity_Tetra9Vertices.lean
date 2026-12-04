import Rigidity_Tetra9Frame
import Rigidity_TetraDecision
open SparseHalfSuite.ChvatalModel.Tetra
namespace SparseHalfSuite.ChvatalModel.Supports.Tet9

def corners_r0 : Fin 4→Fin 14→ℚ := halfSplitQ 2 3 root
def corners_r1 : Fin 4→Fin 14→ℚ := halfSplitQ 3 2 root
def corners_r00 : Fin 4→Fin 14→ℚ := halfSplitQ 1 3 corners_r0
def corners_r01 : Fin 4→Fin 14→ℚ := halfSplitQ 3 1 corners_r0
def corners_r10 : Fin 4→Fin 14→ℚ := halfSplitQ 1 2 corners_r1
def corners_r11 : Fin 4→Fin 14→ℚ := halfSplitQ 2 1 corners_r1
def corners_r000 : Fin 4→Fin 14→ℚ := halfSplitQ 0 3 corners_r00
def corners_r001 : Fin 4→Fin 14→ℚ := halfSplitQ 3 0 corners_r00
def corners_r100 : Fin 4→Fin 14→ℚ := halfSplitQ 0 2 corners_r10
def corners_r101 : Fin 4→Fin 14→ℚ := halfSplitQ 2 0 corners_r10
def corners_r110 : Fin 4→Fin 14→ℚ := halfSplitQ 0 1 corners_r11
def corners_r111 : Fin 4→Fin 14→ℚ := halfSplitQ 1 0 corners_r11
def corners_r0000 : Fin 4→Fin 14→ℚ := halfSplitQ 2 3 corners_r000
def corners_r0001 : Fin 4→Fin 14→ℚ := halfSplitQ 3 2 corners_r000
def corners_r0010 : Fin 4→Fin 14→ℚ := halfSplitQ 0 2 corners_r001
def corners_r0011 : Fin 4→Fin 14→ℚ := halfSplitQ 2 0 corners_r001
def corners_r1000 : Fin 4→Fin 14→ℚ := halfSplitQ 2 3 corners_r100
def corners_r1001 : Fin 4→Fin 14→ℚ := halfSplitQ 3 2 corners_r100
def corners_r1010 : Fin 4→Fin 14→ℚ := halfSplitQ 0 3 corners_r101
def corners_r1011 : Fin 4→Fin 14→ℚ := halfSplitQ 3 0 corners_r101
def corners_r1110 : Fin 4→Fin 14→ℚ := halfSplitQ 0 3 corners_r111
def corners_r1111 : Fin 4→Fin 14→ℚ := halfSplitQ 3 0 corners_r111
def corners_r10100 : Fin 4→Fin 14→ℚ := halfSplitQ 0 1 corners_r1010
def corners_r10101 : Fin 4→Fin 14→ℚ := halfSplitQ 1 0 corners_r1010

theorem root_normalized : ∀ i,(∑ j,root i j)=1 := by decide +kernel

end SparseHalfSuite.ChvatalModel.Supports.Tet9
#print axioms SparseHalfSuite.ChvatalModel.Supports.Tet9.root_normalized
