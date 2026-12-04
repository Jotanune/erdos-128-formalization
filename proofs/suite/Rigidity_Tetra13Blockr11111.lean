import Rigidity_Tetra13Vertices
open SparseHalfSuite.ChvatalModel.Tetra
namespace SparseHalfSuite.ChvatalModel.Supports.Tet13

def tree_r11111 : ProfileTree (Fin 15) := .leaf ![![(0),(0),(0),(0),(0),(1/6),(0),(1/6),(0),(1/6),(0),(0),(0),(0),(0)],![(0),(0),(1/12),(0),(0),(1/12),(0),(1/6),(0),(1/6),(0),(0),(0),(0),(0)],![(0),(0),(1/24),(0),(1/24),(1/12),(0),(1/8),(0),(1/8),(0),(1/24),(0),(1/24),(0)],![(1/36),(0),(1/36),(0),(0),(1/9),(0),(1/9),(0),(1/9),(0),(1/24),(0),(5/72),(0)]]
theorem check_r11111 : (tree_r11111).check E corners_r11111=true := by decide +kernel
theorem valid_r11111 : (tree_r11111).Valid E corners_r11111 := ((tree_r11111).check_iff E _).mp check_r11111

end SparseHalfSuite.ChvatalModel.Supports.Tet13
#print axioms SparseHalfSuite.ChvatalModel.Supports.Tet13.check_r11111
#print axioms SparseHalfSuite.ChvatalModel.Supports.Tet13.valid_r11111
