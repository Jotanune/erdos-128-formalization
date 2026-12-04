import HCOuter
import Coverage243

namespace HybridFiniteLift.HC

def coreIx (v : Nat) : Fin 38 := ⟨(v%64)%38, Nat.mod_lt _ (by decide)⟩
def orderIx (v : Nat) : Fin 720 := ⟨((v>>>6)%1024)%720, Nat.mod_lt _ (by decide)⟩
def xMask (v : Nat) := (v>>>16)%64
def yMask (v : Nat) := (v>>>22)%64
def tailEdge (v : Nat) := v.testBit 28
def rootMatrix (v : Nat) := coreMatrices.getD (coreIx v).val 0
def rootImage (v : Nat) := coreImages.getD (coreIx v).val #[]
def localRoot (a : Positions) (b : Fin 7) (v : Nat) (i : Fin 6) : Positions :=
  rootSlot a b (vertex6 (rankedWords.getD (orderIx v).val 0) i)

def boardOK (whole v : Nat) (a : Positions) (b : Fin 7) : Prop :=
  (∀ i j : Fin 6, Catalogue.raw 8 whole (localRoot a b v i) (localRoot a b v j) =
    Catalogue.raw 6 (rootMatrix v) i j) ∧
  (∀ i : Fin 6, Catalogue.raw 8 whole (localRoot a b v i) a = (xMask v).testBit i.val) ∧
  (∀ i : Fin 6, Catalogue.raw 8 whole (localRoot a b v i) (otherSlot a b) = (yMask v).testBit i.val) ∧
  Catalogue.raw 8 whole a (otherSlot a b) = tailEdge v

instance (whole v : Nat) (a : Positions) (b : Fin 7) : Decidable (boardOK whole v a b) := by
  unfold boardOK
  infer_instance

theorem board_price (q : Recipe) (hq : q ∈ actual) (whole v : Nat)
    (hw : Catalogue.matrixValid 8 whole) (hv : Catalogue.matrixValid 6 (rootMatrix v))
    (a : Positions) (b : Fin 7) (matchCell : boardOK whole v a b)
    (ranks : ∀ i : Fin 720, rankCorrect i.val)
    (images : ∀ r : Fin 720, imagesCorrect (rootMatrix v) (rootImage v) r.val) :
    profileTotal q (profileOf (Catalogue.decode 8 whole hw) (rootSlot a b) a (otherSlot a b)) =
      compressedTotal q (rootImage v) (xMask v) (yMask v) (tailEdge v) := by
  let r := orderIx v
  have mask (i : Fin 6) : unrank 6 r i = vertex6 (rankedWords.getD r.val 0) i := by
    rw [unrank_apply]
    symm
    simpa only [Nat.mod_eq_of_lt (show r.val < 720 from r.isLt)] using ranks r i
  apply one_outer_price q hq _ a b (rootMatrix v) hv (unrank 6 r) (xMask v) (yMask v) (tailEdge v)
  · intro i j
    rw [mask i,mask j]
    exact matchCell.1 i j
  · intro i
    rw [mask]
    exact matchCell.2.1 i
  · intro i
    rw [mask]
    exact matchCell.2.2.1 i
  · exact matchCell.2.2.2
  · exact images
  · exact ranks

end HybridFiniteLift.HC
#print axioms HybridFiniteLift.HC.board_price
