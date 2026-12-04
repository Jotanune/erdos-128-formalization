import Rigidity_Tetra13Bound
import Rigidity_Tetra13Blockr010
import Rigidity_Tetra13Blockr110
import Rigidity_Tetra13Blockr0011
import Rigidity_Tetra13Blockr0111
import Rigidity_Tetra13Blockr1000
import Rigidity_Tetra13Blockr1001
import Rigidity_Tetra13Blockr1010
import Rigidity_Tetra13Blockr1110
import Rigidity_Tetra13Blockr00000
import Rigidity_Tetra13Blockr00001
import Rigidity_Tetra13Blockr00010
import Rigidity_Tetra13Blockr00101
import Rigidity_Tetra13Blockr01100
import Rigidity_Tetra13Blockr01101
import Rigidity_Tetra13Blockr10110
import Rigidity_Tetra13Blockr10111
import Rigidity_Tetra13Blockr11111
import Rigidity_Tetra13Blockr000110
import Rigidity_Tetra13Blockr001000
import Rigidity_Tetra13Blockr001001
import Rigidity_Tetra13Blockr111100
import Rigidity_Tetra13Blockr0001110
import Rigidity_Tetra13Blockr0001111
import Rigidity_Tetra13Blockr1111010
import Rigidity_Tetra13Blockr11110110
import Rigidity_Tetra13Blockr11110111
open SparseHalfSuite.ChvatalModel.Tetra
namespace SparseHalfSuite.ChvatalModel.Supports.Tet13

def tree_r1111011 : ProfileTree (Fin 15) := .split 1 3 tree_r11110110 tree_r11110111
theorem valid_r1111011 : (tree_r1111011).Valid E corners_r1111011 := ⟨by decide,valid_r11110110,valid_r11110111⟩
def tree_r111101 : ProfileTree (Fin 15) := .split 1 2 tree_r1111010 tree_r1111011
theorem valid_r111101 : (tree_r111101).Valid E corners_r111101 := ⟨by decide,valid_r1111010,valid_r1111011⟩
def tree_r000111 : ProfileTree (Fin 15) := .split 0 3 tree_r0001110 tree_r0001111
theorem valid_r000111 : (tree_r000111).Valid E corners_r000111 := ⟨by decide,valid_r0001110,valid_r0001111⟩
def tree_r11110 : ProfileTree (Fin 15) := .split 2 3 tree_r111100 tree_r111101
theorem valid_r11110 : (tree_r11110).Valid E corners_r11110 := ⟨by decide,valid_r111100,valid_r111101⟩
def tree_r00100 : ProfileTree (Fin 15) := .split 2 3 tree_r001000 tree_r001001
theorem valid_r00100 : (tree_r00100).Valid E corners_r00100 := ⟨by decide,valid_r001000,valid_r001001⟩
def tree_r00011 : ProfileTree (Fin 15) := .split 0 1 tree_r000110 tree_r000111
theorem valid_r00011 : (tree_r00011).Valid E corners_r00011 := ⟨by decide,valid_r000110,valid_r000111⟩
def tree_r1111 : ProfileTree (Fin 15) := .split 0 2 tree_r11110 tree_r11111
theorem valid_r1111 : (tree_r1111).Valid E corners_r1111 := ⟨by decide,valid_r11110,valid_r11111⟩
def tree_r1011 : ProfileTree (Fin 15) := .split 0 1 tree_r10110 tree_r10111
theorem valid_r1011 : (tree_r1011).Valid E corners_r1011 := ⟨by decide,valid_r10110,valid_r10111⟩
def tree_r0110 : ProfileTree (Fin 15) := .split 1 2 tree_r01100 tree_r01101
theorem valid_r0110 : (tree_r0110).Valid E corners_r0110 := ⟨by decide,valid_r01100,valid_r01101⟩
def tree_r0010 : ProfileTree (Fin 15) := .split 0 1 tree_r00100 tree_r00101
theorem valid_r0010 : (tree_r0010).Valid E corners_r0010 := ⟨by decide,valid_r00100,valid_r00101⟩
def tree_r0001 : ProfileTree (Fin 15) := .split 1 2 tree_r00010 tree_r00011
theorem valid_r0001 : (tree_r0001).Valid E corners_r0001 := ⟨by decide,valid_r00010,valid_r00011⟩
def tree_r0000 : ProfileTree (Fin 15) := .split 1 3 tree_r00000 tree_r00001
theorem valid_r0000 : (tree_r0000).Valid E corners_r0000 := ⟨by decide,valid_r00000,valid_r00001⟩
def tree_r111 : ProfileTree (Fin 15) := .split 0 3 tree_r1110 tree_r1111
theorem valid_r111 : (tree_r111).Valid E corners_r111 := ⟨by decide,valid_r1110,valid_r1111⟩
def tree_r101 : ProfileTree (Fin 15) := .split 0 3 tree_r1010 tree_r1011
theorem valid_r101 : (tree_r101).Valid E corners_r101 := ⟨by decide,valid_r1010,valid_r1011⟩
def tree_r100 : ProfileTree (Fin 15) := .split 2 3 tree_r1000 tree_r1001
theorem valid_r100 : (tree_r100).Valid E corners_r100 := ⟨by decide,valid_r1000,valid_r1001⟩
def tree_r011 : ProfileTree (Fin 15) := .split 0 3 tree_r0110 tree_r0111
theorem valid_r011 : (tree_r011).Valid E corners_r011 := ⟨by decide,valid_r0110,valid_r0111⟩
def tree_r001 : ProfileTree (Fin 15) := .split 0 2 tree_r0010 tree_r0011
theorem valid_r001 : (tree_r001).Valid E corners_r001 := ⟨by decide,valid_r0010,valid_r0011⟩
def tree_r000 : ProfileTree (Fin 15) := .split 2 3 tree_r0000 tree_r0001
theorem valid_r000 : (tree_r000).Valid E corners_r000 := ⟨by decide,valid_r0000,valid_r0001⟩
def tree_r11 : ProfileTree (Fin 15) := .split 0 1 tree_r110 tree_r111
theorem valid_r11 : (tree_r11).Valid E corners_r11 := ⟨by decide,valid_r110,valid_r111⟩
def tree_r10 : ProfileTree (Fin 15) := .split 0 2 tree_r100 tree_r101
theorem valid_r10 : (tree_r10).Valid E corners_r10 := ⟨by decide,valid_r100,valid_r101⟩
def tree_r01 : ProfileTree (Fin 15) := .split 0 1 tree_r010 tree_r011
theorem valid_r01 : (tree_r01).Valid E corners_r01 := ⟨by decide,valid_r010,valid_r011⟩
def tree_r00 : ProfileTree (Fin 15) := .split 0 3 tree_r000 tree_r001
theorem valid_r00 : (tree_r00).Valid E corners_r00 := ⟨by decide,valid_r000,valid_r001⟩
def tree_r1 : ProfileTree (Fin 15) := .split 1 2 tree_r10 tree_r11
theorem valid_r1 : (tree_r1).Valid E corners_r1 := ⟨by decide,valid_r10,valid_r11⟩
def tree_r0 : ProfileTree (Fin 15) := .split 1 3 tree_r00 tree_r01
theorem valid_r0 : (tree_r0).Valid E corners_r0 := ⟨by decide,valid_r00,valid_r01⟩
def tree_r : ProfileTree (Fin 15) := .split 2 3 tree_r0 tree_r1
theorem valid_r : (tree_r).Valid E root := ⟨by decide,valid_r0,valid_r1⟩

theorem certified_orbit : OrbitBound 13 (23/1152) := tree_bound tree_r valid_r

end SparseHalfSuite.ChvatalModel.Supports.Tet13
#print axioms SparseHalfSuite.ChvatalModel.Supports.Tet13.valid_r1111011
#print axioms SparseHalfSuite.ChvatalModel.Supports.Tet13.valid_r111101
#print axioms SparseHalfSuite.ChvatalModel.Supports.Tet13.valid_r000111
#print axioms SparseHalfSuite.ChvatalModel.Supports.Tet13.valid_r11110
#print axioms SparseHalfSuite.ChvatalModel.Supports.Tet13.valid_r00100
#print axioms SparseHalfSuite.ChvatalModel.Supports.Tet13.valid_r00011
#print axioms SparseHalfSuite.ChvatalModel.Supports.Tet13.valid_r1111
#print axioms SparseHalfSuite.ChvatalModel.Supports.Tet13.valid_r1011
#print axioms SparseHalfSuite.ChvatalModel.Supports.Tet13.valid_r0110
#print axioms SparseHalfSuite.ChvatalModel.Supports.Tet13.valid_r0010
#print axioms SparseHalfSuite.ChvatalModel.Supports.Tet13.valid_r0001
#print axioms SparseHalfSuite.ChvatalModel.Supports.Tet13.valid_r0000
#print axioms SparseHalfSuite.ChvatalModel.Supports.Tet13.valid_r111
#print axioms SparseHalfSuite.ChvatalModel.Supports.Tet13.valid_r101
#print axioms SparseHalfSuite.ChvatalModel.Supports.Tet13.valid_r100
#print axioms SparseHalfSuite.ChvatalModel.Supports.Tet13.valid_r011
#print axioms SparseHalfSuite.ChvatalModel.Supports.Tet13.valid_r001
#print axioms SparseHalfSuite.ChvatalModel.Supports.Tet13.valid_r000
#print axioms SparseHalfSuite.ChvatalModel.Supports.Tet13.valid_r11
#print axioms SparseHalfSuite.ChvatalModel.Supports.Tet13.valid_r10
#print axioms SparseHalfSuite.ChvatalModel.Supports.Tet13.valid_r01
#print axioms SparseHalfSuite.ChvatalModel.Supports.Tet13.valid_r00
#print axioms SparseHalfSuite.ChvatalModel.Supports.Tet13.valid_r1
#print axioms SparseHalfSuite.ChvatalModel.Supports.Tet13.valid_r0
#print axioms SparseHalfSuite.ChvatalModel.Supports.Tet13.valid_r
#print axioms SparseHalfSuite.ChvatalModel.Supports.Tet13.certified_orbit
