import Rigidity_Tetra9Vertices
open SparseHalfSuite.ChvatalModel.Tetra
namespace SparseHalfSuite.ChvatalModel.Supports.Tet9

def tree_r110 : ProfileTree (Fin 14) := .leaf ![![(1/12),(1/12),(0),(1/12),(0),(0),(0),(0),(0),(1/12),(0),(1/12),(0),(1/12)],![(0),(1/6),(0),(1/6),(0),(0),(0),(0),(0),(1/6),(0),(0),(0),(0)],![(0),(5/36),(0),(5/36),(0),(0),(0),(1/18),(0),(5/36),(0),(1/36),(0),(0)],![(0),(1/9),(0),(1/18),(0),(0),(0),(1/9),(0),(1/18),(0),(1/9),(0),(1/18)]]
theorem check_r110 : (tree_r110).check E corners_r110=true := by decide +kernel
theorem valid_r110 : (tree_r110).Valid E corners_r110 := ((tree_r110).check_iff E _).mp check_r110

end SparseHalfSuite.ChvatalModel.Supports.Tet9
#print axioms SparseHalfSuite.ChvatalModel.Supports.Tet9.check_r110
#print axioms SparseHalfSuite.ChvatalModel.Supports.Tet9.valid_r110
