import HCBoard
import HCBitLogic

namespace HybridFiniteLift.HC

def itemCell (v : Nat) := v%536870912
def itemPositions (v : Nat) := (v>>>29)%262144
def itemMatrix (v : Nat) := v>>>47

def indexPair (w : Nat) (i : Fin 6) : Positions := place w (pos6 i)

def boardItem (wd aux : Nat) (a : Positions) (b : Fin 7) : Prop :=
  let v := itemCell aux
  let w := itemPositions aux
  let c := itemMatrix aux
  c = rootMatrix v ∧
  (∀ i : Fin 6, localRoot a b v i = indexPair w i) ∧
  (∀ t : Fin 15, Catalogue.raw 8 wd (indexPair w (lhs t)) (indexPair w (rhs t)) =
      Catalogue.raw 6 c (lhs t) (rhs t)) ∧
  (∀ i : Fin 6, Catalogue.raw 8 wd (indexPair w i) a = (xMask v).testBit i.val) ∧
  (∀ i : Fin 6, Catalogue.raw 8 wd (indexPair w i) (otherSlot a b) = (yMask v).testBit i.val) ∧
  Catalogue.raw 8 wd a (otherSlot a b) = tailEdge v

instance (wd aux : Nat) (a : Positions) (b : Fin 7) : Decidable (boardItem wd aux a b) := by
  unfold boardItem
  infer_instance

theorem item_geom (wd aux : Nat) (a : Positions) (b : Fin 7) (h : boardItem wd aux a b)
    (wvalid : Catalogue.matrixValid 8 wd) (cvalid : Catalogue.matrixValid 6 (rootMatrix (itemCell aux))) :
    boardOK wd (itemCell aux) a b := by
  obtain ⟨eq,pos,up,lo,hi,edge⟩ := h
  have full (i j : Fin 6) : Catalogue.raw 8 wd (indexPair (itemPositions aux) i) (indexPair (itemPositions aux) j) =
       Catalogue.raw 6 (rootMatrix (itemCell aux)) i j := by
    by_cases same : i=j
    · subst j
      rw [wvalid.2.1,cvalid.2.1]
    · rcases pair_decode i j same with ⟨f,g⟩|⟨f,g⟩
      · have d := up (positionPair i j)
        simpa only [f,g,eq] using d
      · have d := up (positionPair i j)
        rw [f,g,eq] at d
        exact (wvalid.1 _ _).trans (d.trans (cvalid.1 _ _))
  exact ⟨fun i j => by simpa only [pos] using full i j,
    fun i => by simpa only [pos] using lo i,fun i => by simpa only [pos] using hi i,edge⟩

end HybridFiniteLift.HC
#print axioms HybridFiniteLift.HC.item_geom
