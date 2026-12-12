import Rigidity_Tetra13Vertices
open SparseHalfSuite.ChvatalModel.Tetra
namespace SparseHalfSuite.ChvatalModel.Supports.Tet13

def tree_r01101 : ProfileTree (Fin 15) := .leaf ![![(1/12),(1/36),(0),(0),(1/24),(1/72),(0),(11/72),(0),(0),(0),(0),(11/72),(1/36),(0)],![(1/12),(0),(0),(0),(1/12),(0),(0),(1/6),(0),(0),(0),(0),(1/6),(0),(0)],![(1/24),(5/72),(0),(0),(1/24),(1/18),(0),(1/9),(0),(0),(0),(0),(1/9),(5/72),(0)],![(0),(1/18),(0),(0),(1/12),(1/36),(0),(5/36),(0),(0),(0),(0),(5/36),(1/18),(0)]]
theorem check_r01101 : (tree_r01101).check E corners_r01101=true := by decide +kernel
theorem valid_r01101 : (tree_r01101).Valid E corners_r01101 := ((tree_r01101).check_iff E _).mp check_r01101

end SparseHalfSuite.ChvatalModel.Supports.Tet13
#print axioms SparseHalfSuite.ChvatalModel.Supports.Tet13.check_r01101
#print axioms SparseHalfSuite.ChvatalModel.Supports.Tet13.valid_r01101
