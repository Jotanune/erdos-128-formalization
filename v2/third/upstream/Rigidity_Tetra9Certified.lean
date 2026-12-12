import Rigidity_Tetra9Bound
import Rigidity_Tetra9Blockr01
import Rigidity_Tetra9Blockr110
import Rigidity_Tetra9Blockr0000
import Rigidity_Tetra9Blockr0001
import Rigidity_Tetra9Blockr0010
import Rigidity_Tetra9Blockr0011
import Rigidity_Tetra9Blockr1000
import Rigidity_Tetra9Blockr1001
import Rigidity_Tetra9Blockr1011
import Rigidity_Tetra9Blockr1110
import Rigidity_Tetra9Blockr1111
import Rigidity_Tetra9Blockr10100
import Rigidity_Tetra9Blockr10101
open SparseHalfSuite.ChvatalModel.Tetra
namespace SparseHalfSuite.ChvatalModel.Supports.Tet9

def tree_r1010 : ProfileTree (Fin 14) := .split 0 1 tree_r10100 tree_r10101
theorem valid_r1010 : (tree_r1010).Valid E corners_r1010 := ⟨by decide,valid_r10100,valid_r10101⟩
def tree_r111 : ProfileTree (Fin 14) := .split 0 3 tree_r1110 tree_r1111
theorem valid_r111 : (tree_r111).Valid E corners_r111 := ⟨by decide,valid_r1110,valid_r1111⟩
def tree_r101 : ProfileTree (Fin 14) := .split 0 3 tree_r1010 tree_r1011
theorem valid_r101 : (tree_r101).Valid E corners_r101 := ⟨by decide,valid_r1010,valid_r1011⟩
def tree_r100 : ProfileTree (Fin 14) := .split 2 3 tree_r1000 tree_r1001
theorem valid_r100 : (tree_r100).Valid E corners_r100 := ⟨by decide,valid_r1000,valid_r1001⟩
def tree_r001 : ProfileTree (Fin 14) := .split 0 2 tree_r0010 tree_r0011
theorem valid_r001 : (tree_r001).Valid E corners_r001 := ⟨by decide,valid_r0010,valid_r0011⟩
def tree_r000 : ProfileTree (Fin 14) := .split 2 3 tree_r0000 tree_r0001
theorem valid_r000 : (tree_r000).Valid E corners_r000 := ⟨by decide,valid_r0000,valid_r0001⟩
def tree_r11 : ProfileTree (Fin 14) := .split 0 1 tree_r110 tree_r111
theorem valid_r11 : (tree_r11).Valid E corners_r11 := ⟨by decide,valid_r110,valid_r111⟩
def tree_r10 : ProfileTree (Fin 14) := .split 0 2 tree_r100 tree_r101
theorem valid_r10 : (tree_r10).Valid E corners_r10 := ⟨by decide,valid_r100,valid_r101⟩
def tree_r00 : ProfileTree (Fin 14) := .split 0 3 tree_r000 tree_r001
theorem valid_r00 : (tree_r00).Valid E corners_r00 := ⟨by decide,valid_r000,valid_r001⟩
def tree_r1 : ProfileTree (Fin 14) := .split 1 2 tree_r10 tree_r11
theorem valid_r1 : (tree_r1).Valid E corners_r1 := ⟨by decide,valid_r10,valid_r11⟩
def tree_r0 : ProfileTree (Fin 14) := .split 1 3 tree_r00 tree_r01
theorem valid_r0 : (tree_r0).Valid E corners_r0 := ⟨by decide,valid_r00,valid_r01⟩
def tree_r : ProfileTree (Fin 14) := .split 2 3 tree_r0 tree_r1
theorem valid_r : (tree_r).Valid E root := ⟨by decide,valid_r0,valid_r1⟩

theorem certified_orbit : OrbitBound 9 (23/1152) := tree_bound tree_r valid_r

end SparseHalfSuite.ChvatalModel.Supports.Tet9
#print axioms SparseHalfSuite.ChvatalModel.Supports.Tet9.valid_r1010
#print axioms SparseHalfSuite.ChvatalModel.Supports.Tet9.valid_r111
#print axioms SparseHalfSuite.ChvatalModel.Supports.Tet9.valid_r101
#print axioms SparseHalfSuite.ChvatalModel.Supports.Tet9.valid_r100
#print axioms SparseHalfSuite.ChvatalModel.Supports.Tet9.valid_r001
#print axioms SparseHalfSuite.ChvatalModel.Supports.Tet9.valid_r000
#print axioms SparseHalfSuite.ChvatalModel.Supports.Tet9.valid_r11
#print axioms SparseHalfSuite.ChvatalModel.Supports.Tet9.valid_r10
#print axioms SparseHalfSuite.ChvatalModel.Supports.Tet9.valid_r00
#print axioms SparseHalfSuite.ChvatalModel.Supports.Tet9.valid_r1
#print axioms SparseHalfSuite.ChvatalModel.Supports.Tet9.valid_r0
#print axioms SparseHalfSuite.ChvatalModel.Supports.Tet9.valid_r
#print axioms SparseHalfSuite.ChvatalModel.Supports.Tet9.certified_orbit
