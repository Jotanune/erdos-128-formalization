import Rigidity_TetraRational
open Finset R3Spectral
namespace SparseHalfSuite.ChvatalModel.Tetra
noncomputable section

inductive ProfileTree (I : Type) where
  | leaf (profiles : Fin 4→I→ℚ)
  | split (i j : Fin 4) (left right : ProfileTree I)

variable {I : Type} [Fintype I]

def ProfileTree.Valid (E : I→I→Bool) : ProfileTree I→(Fin 4→I→ℚ)→Prop
  | .leaf h,w=>RationalLeaf E w h
  | .split i j l r,w=>i≠j ∧ l.Valid E (halfSplitQ i j w) ∧ r.Valid E (halfSplitQ j i w)

theorem ProfileTree.covers (E : I→I→Bool) (t : ProfileTree I) (w : Fin 4→I→ℚ) (ok : t.Valid E w) :
    Covered (massMatrix E) (fun k v=>(w k v:ℝ)) (23/1152) := by
  induction t generalizing w with
  | leaf h=>exact rational_profiles E w h ok
  | split i j l r ihl ihr=>exact rational_bisection E w ok.1 (ihl _ ok.2.1) (ihr _ ok.2.2)

end
end SparseHalfSuite.ChvatalModel.Tetra
#print axioms SparseHalfSuite.ChvatalModel.Tetra.ProfileTree.covers
