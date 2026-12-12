import Rigidity_Tetra13Vertices
open SparseHalfSuite.ChvatalModel.Tetra
namespace SparseHalfSuite.ChvatalModel.Supports.Tet13

def tree_r11110110 : ProfileTree (Fin 15) := .split 0 2 (.leaf ![![(1/16),(1/24),(1/16),(1/24),(0),(1/24),(0),(0),(0),(1/8),(0),(0),(0),(0),(1/8)],![(1/16),(11/288),(5/72),(1/32),(0),(5/144),(0),(0),(0),(19/144),(0),(0),(0),(0),(19/144)],![(1/24),(1/24),(1/12),(1/24),(0),(1/24),(0),(0),(0),(1/8),(0),(0),(0),(0),(1/8)],![(1/24),(11/144),(1/18),(1/16),(1/72),(1/18),(0),(0),(0),(7/72),(0),(0),(0),(0),(7/72)]]) (.leaf ![![(1/12),(1/24),(1/24),(0),(1/24),(0),(0),(0),(0),(0),(0),(0),(1/8),(1/24),(1/8)],![(1/16),(11/288),(5/72),(0),(1/16),(0),(0),(0),(0),(0),(0),(0),(19/144),(1/288),(19/144)],![(1/16),(1/24),(1/16),(0),(1/16),(0),(0),(0),(0),(0),(0),(0),(1/8),(1/48),(1/8)],![(1/24),(11/144),(1/18),(1/72),(1/24),(0),(0),(0),(0),(0),(0),(0),(7/72),(11/144),(7/72)]])
theorem check_r11110110 : (tree_r11110110).check E corners_r11110110=true := by decide +kernel
theorem valid_r11110110 : (tree_r11110110).Valid E corners_r11110110 := ((tree_r11110110).check_iff E _).mp check_r11110110

end SparseHalfSuite.ChvatalModel.Supports.Tet13
#print axioms SparseHalfSuite.ChvatalModel.Supports.Tet13.check_r11110110
#print axioms SparseHalfSuite.ChvatalModel.Supports.Tet13.valid_r11110110
