import Rigidity_Tetra13Vertices
open SparseHalfSuite.ChvatalModel.Tetra
namespace SparseHalfSuite.ChvatalModel.Supports.Tet13

def tree_r1010 : ProfileTree (Fin 15) := .leaf ![![(1/12),(5/72),(1/36),(1/24),(0),(1/9),(0),(1/18),(0),(0),(0),(1/24),(0),(5/72),(0)],![(0),(1/12),(1/12),(1/12),(1/12),(0),(0),(0),(0),(0),(0),(1/12),(0),(1/12),(0)],![(1/12),(1/12),(0),(1/12),(0),(1/12),(0),(0),(0),(0),(0),(1/12),(0),(1/12),(0)],![(0),(5/36),(1/18),(1/12),(0),(1/18),(0),(0),(0),(0),(0),(1/12),(0),(1/12),(0)]]
theorem check_r1010 : (tree_r1010).check E corners_r1010=true := by decide +kernel
theorem valid_r1010 : (tree_r1010).Valid E corners_r1010 := ((tree_r1010).check_iff E _).mp check_r1010

end SparseHalfSuite.ChvatalModel.Supports.Tet13
#print axioms SparseHalfSuite.ChvatalModel.Supports.Tet13.check_r1010
#print axioms SparseHalfSuite.ChvatalModel.Supports.Tet13.valid_r1010
