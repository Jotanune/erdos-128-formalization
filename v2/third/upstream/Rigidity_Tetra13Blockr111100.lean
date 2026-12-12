import Rigidity_Tetra13Vertices
open SparseHalfSuite.ChvatalModel.Tetra
namespace SparseHalfSuite.ChvatalModel.Supports.Tet13

def tree_r111100 : ProfileTree (Fin 15) := .split 1 3 (.leaf ![![(0),(0),(1/24),(0),(1/24),(1/12),(0),(1/8),(0),(1/8),(0),(1/24),(0),(1/24),(0)],![(0),(0),(1/18),(0),(1/24),(7/72),(0),(5/36),(0),(5/36),(0),(1/48),(0),(1/144),(0)],![(0),(0),(1/18),(0),(1/24),(1/18),(1/72),(7/72),(0),(7/72),(0),(1/16),(0),(11/144),(0)],![(0),(0),(1/36),(0),(0),(1/9),(1/36),(1/9),(0),(1/9),(0),(1/24),(0),(5/72),(0)]]) (.leaf ![![(1/12),(1/24),(1/24),(1/24),(0),(0),(0),(0),(0),(0),(1/24),(0),(1/8),(0),(1/8)],![(1/12),(0),(1/12),(0),(0),(0),(0),(0),(0),(0),(0),(0),(1/6),(0),(1/6)],![(1/24),(11/144),(1/18),(1/16),(0),(0),(0),(0),(1/144),(0),(1/16),(0),(7/72),(0),(7/72)],![(1/12),(5/144),(1/18),(1/48),(0),(0),(0),(0),(1/144),(0),(1/48),(0),(5/36),(0),(5/36)]])
theorem check_r111100 : (tree_r111100).check E corners_r111100=true := by decide +kernel
theorem valid_r111100 : (tree_r111100).Valid E corners_r111100 := ((tree_r111100).check_iff E _).mp check_r111100

end SparseHalfSuite.ChvatalModel.Supports.Tet13
#print axioms SparseHalfSuite.ChvatalModel.Supports.Tet13.check_r111100
#print axioms SparseHalfSuite.ChvatalModel.Supports.Tet13.valid_r111100
