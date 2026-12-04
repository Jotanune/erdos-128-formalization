import Rigidity_TetraTree
namespace SparseHalfSuite.ChvatalModel.Tetra
variable {I : Type} [Fintype I]

def ProfileTree.check (E : I→I→Bool) : ProfileTree I→(Fin 4→I→ℚ)→Bool
  | .leaf h,w=>decide (RationalLeaf E w h)
  | .split i j l r,w=>decide (i≠j) && l.check E (halfSplitQ i j w) && r.check E (halfSplitQ j i w)

theorem ProfileTree.check_iff (E : I→I→Bool) (t : ProfileTree I) (w : Fin 4→I→ℚ) :
    t.check E w=true ↔ t.Valid E w := by
  induction t generalizing w with
  | leaf h=>simp [ProfileTree.check,ProfileTree.Valid]
  | split i j l r ihl ihr=>simp only [ProfileTree.check,ProfileTree.Valid,Bool.and_eq_true,decide_eq_true_eq,ihl,ihr,and_assoc]
end SparseHalfSuite.ChvatalModel.Tetra
#print axioms SparseHalfSuite.ChvatalModel.Tetra.ProfileTree.check_iff
