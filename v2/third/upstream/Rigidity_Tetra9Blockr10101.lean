import Rigidity_Tetra9Vertices
open SparseHalfSuite.ChvatalModel.Tetra
namespace SparseHalfSuite.ChvatalModel.Supports.Tet9

def tree_r10101 : ProfileTree (Fin 14) := .leaf ![![(0),(0),(0),(0),(0),(0),(5/36),(1/18),(1/9),(1/36),(0),(5/36),(0),(1/36)],![(1/72),(0),(0),(0),(0),(1/24),(7/72),(1/18),(1/18),(1/12),(0),(7/72),(0),(1/18)],![(0),(0),(0),(0),(0),(0),(5/36),(1/18),(1/12),(1/18),(0),(5/36),(0),(1/36)],![(0),(0),(0),(0),(0),(0),(1/9),(1/9),(1/18),(1/18),(0),(1/9),(0),(1/18)]]
theorem check_r10101 : (tree_r10101).check E corners_r10101=true := by decide +kernel
theorem valid_r10101 : (tree_r10101).Valid E corners_r10101 := ((tree_r10101).check_iff E _).mp check_r10101

end SparseHalfSuite.ChvatalModel.Supports.Tet9
#print axioms SparseHalfSuite.ChvatalModel.Supports.Tet9.check_r10101
#print axioms SparseHalfSuite.ChvatalModel.Supports.Tet9.valid_r10101
