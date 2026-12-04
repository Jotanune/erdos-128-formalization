import Rigidity_Tetra13Vertices
open SparseHalfSuite.ChvatalModel.Tetra
namespace SparseHalfSuite.ChvatalModel.Supports.Tet13

def tree_r00101 : ProfileTree (Fin 15) := .split 2 3 (.leaf ![![(1/12),(5/72),(1/36),(1/36),(0),(0),(0),(0),(0),(0),(0),(0),(1/9),(5/72),(1/9)],![(1/24),(1/16),(1/12),(0),(1/24),(0),(0),(0),(0),(0),(0),(0),(1/8),(1/48),(1/8)],![(1/24),(7/72),(1/18),(1/72),(0),(0),(0),(0),(0),(0),(0),(0),(7/72),(7/72),(7/72)],![(1/12),(1/18),(1/18),(0),(0),(0),(0),(0),(0),(0),(0),(0),(5/36),(1/36),(5/36)]]) (.leaf ![![(1/12),(5/72),(1/36),(1/24),(0),(1/9),(0),(1/18),(0),(0),(0),(1/24),(0),(5/72),(0)],![(1/24),(1/16),(1/12),(1/48),(1/24),(1/12),(0),(1/12),(0),(0),(0),(1/48),(0),(1/16),(0)],![(0),(5/36),(1/18),(1/12),(0),(1/18),(0),(0),(0),(0),(0),(1/12),(0),(1/12),(0)],![(1/24),(7/72),(1/18),(1/24),(0),(7/72),(0),(1/36),(0),(0),(0),(1/24),(0),(7/72),(0)]])
theorem check_r00101 : (tree_r00101).check E corners_r00101=true := by decide +kernel
theorem valid_r00101 : (tree_r00101).Valid E corners_r00101 := ((tree_r00101).check_iff E _).mp check_r00101

end SparseHalfSuite.ChvatalModel.Supports.Tet13
#print axioms SparseHalfSuite.ChvatalModel.Supports.Tet13.check_r00101
#print axioms SparseHalfSuite.ChvatalModel.Supports.Tet13.valid_r00101
