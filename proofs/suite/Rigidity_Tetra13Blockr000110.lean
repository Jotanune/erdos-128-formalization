import Rigidity_Tetra13Vertices
open SparseHalfSuite.ChvatalModel.Tetra
namespace SparseHalfSuite.ChvatalModel.Supports.Tet13

def tree_r000110 : ProfileTree (Fin 15) := .leaf ![![(1/24),(1/18),(0),(0),(1/24),(1/36),(0),(5/36),(0),(0),(0),(0),(5/36),(1/18),(0)],![(0),(1/18),(0),(0),(1/12),(1/36),(0),(5/36),(0),(0),(0),(0),(5/36),(1/18),(0)],![(0),(7/72),(1/72),(0),(1/24),(1/18),(0),(7/72),(0),(0),(0),(0),(7/72),(7/72),(0)],![(0),(1/8),(0),(0),(0),(1/12),(0),(1/12),(0),(0),(0),(0),(1/12),(1/8),(0)]]
theorem check_r000110 : (tree_r000110).check E corners_r000110=true := by decide +kernel
theorem valid_r000110 : (tree_r000110).Valid E corners_r000110 := ((tree_r000110).check_iff E _).mp check_r000110

end SparseHalfSuite.ChvatalModel.Supports.Tet13
#print axioms SparseHalfSuite.ChvatalModel.Supports.Tet13.check_r000110
#print axioms SparseHalfSuite.ChvatalModel.Supports.Tet13.valid_r000110
