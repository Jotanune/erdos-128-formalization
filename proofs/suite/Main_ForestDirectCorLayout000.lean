import Main_ForestDirectCorJointPlainE0970F668BF0
open SparseHalfSuite.Cuts SparseHalfSuite.Cuts.DirectPanels.Correlated
namespace SparseHalfSuite.DirectCorLayout000
def bank := SparseHalfSuite.DirectCorJointPlainE0970F668BF0.shelf
def tape : String := "66659/163840,651/1600,131/256,33/64,1/25,2/47,31/64,125/256@j0"
theorem verified : linkedLayout (shelfRegions bank) tape 1=true:=by native_decide
def shelf:=linkedShelf bank tape 1 verified
end SparseHalfSuite.DirectCorLayout000
#print axioms SparseHalfSuite.DirectCorLayout000.verified
