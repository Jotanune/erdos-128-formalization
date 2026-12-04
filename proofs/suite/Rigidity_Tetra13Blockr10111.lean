import Rigidity_Tetra13Vertices
open SparseHalfSuite.ChvatalModel.Tetra
namespace SparseHalfSuite.ChvatalModel.Supports.Tet13

def tree_r10111 : ProfileTree (Fin 15) := .leaf ![![(1/6),(0),(0),(0),(0),(0),(0),(0),(0),(0),(0),(0),(1/6),(0),(1/6)],![(1/12),(1/24),(1/24),(1/24),(0),(0),(0),(0),(0),(0),(1/24),(0),(1/8),(0),(1/8)],![(1/12),(1/12),(0),(1/12),(0),(0),(0),(0),(0),(0),(1/12),(0),(1/12),(0),(1/12)],![(1/12),(5/72),(1/36),(1/24),(0),(1/72),(0),(0),(0),(0),(1/24),(0),(1/9),(0),(1/9)]]
theorem check_r10111 : (tree_r10111).check E corners_r10111=true := by decide +kernel
theorem valid_r10111 : (tree_r10111).Valid E corners_r10111 := ((tree_r10111).check_iff E _).mp check_r10111

end SparseHalfSuite.ChvatalModel.Supports.Tet13
#print axioms SparseHalfSuite.ChvatalModel.Supports.Tet13.check_r10111
#print axioms SparseHalfSuite.ChvatalModel.Supports.Tet13.valid_r10111
