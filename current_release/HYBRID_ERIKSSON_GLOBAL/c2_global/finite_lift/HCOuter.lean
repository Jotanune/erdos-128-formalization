import HCFastTick
import ExecutableCatalogue243

namespace HybridFiniteLift.HC

open scoped BigOperators

theorem profile_ext {P Q : Profile}
    (rootEdge : ∀ i j,P.core.edge i j = Q.core.edge i j)
    (left : ∀ i,P.left i=Q.left i) (right : ∀ i,P.right i=Q.right i) (edge : P.freeEdge=Q.freeEdge) :
    P=Q := by
  cases P with
  | mk A l r e =>
    cases Q with
    | mk B l' r' e' =>
      have g : A=B := Catalogue.graph_ext rootEdge
      cases g; cases funext left; cases funext right
      exact congrArg (Profile.mk A l r) edge

/-- A concrete eight-slot pair with a checked identification of the six remaining root positions. -/
theorem one_outer_price (q : Recipe) (hq : q ∈ actual) (G : TFGraph Positions)
    (a : Positions) (b : Fin 7) (target : Nat) (hv : Catalogue.matrixValid 6 target)
    (iso : Equiv.Perm (Fin 6)) (m n : Nat) (ed : Bool)
    (rootEdges : ∀ i j : Fin 6, G.edge (rootSlot a b (iso i)) (rootSlot a b (iso j)) = Catalogue.raw 6 target i j)
    (maskA : ∀ i : Fin 6, G.edge (rootSlot a b (iso i)) a=m.testBit i.val)
    (maskB : ∀ i : Fin 6, G.edge (rootSlot a b (iso i)) (otherSlot a b)=n.testBit i.val)
    (edge : G.edge a (otherSlot a b)=ed)
    (row : Array Nat) (hrow : ∀ r : Fin 720, imagesCorrect target row r.val)
    (ranks : ∀ i : Fin 720,rankCorrect i.val) :
    profileTotal q (profileOf G (rootSlot a b) a (otherSlot a b)) = compressedTotal q row m n ed := by
  let P := profileOf G (rootSlot a b) a (otherSlot a b)
  have matched : reindexProfile P iso = compressedProfile target hv m n ed :=
    profile_ext rootEdges maskA maskB edge
  exact (profile_under_reindex q P iso).symm.trans
    ((congrArg (profileTotal q) matched).trans (model_price q hq target hv row hrow ranks m n ed))

theorem sparse_ranks (q : Recipe) (row : Array Nat) (u v : Nat) (e : Bool)
    (activeRanks : Finset (Fin 720)) (support : ∀ r : Fin 720,row.getD r.val 0=q.rootCode → r∈activeRanks) :
    compressedTotal q row u v e = ∑ r∈activeRanks, tickFromWord q (row.getD r.val 0)
      (rankedWords.getD r.val 0) u v e := by
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro r _ h
  have off : row.getD r.val 0 ≠ q.rootCode := fun eq => h (support r eq)
  exact if_neg off

end HybridFiniteLift.HC
#print axioms HybridFiniteLift.HC.one_outer_price
#print axioms HybridFiniteLift.HC.sparse_ranks
