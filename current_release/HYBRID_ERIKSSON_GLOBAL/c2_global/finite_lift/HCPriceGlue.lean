import HCVerifiedBuy
import HCPlaneCheck
import HCVerticalAdd

namespace HybridFiniteLift.HC.Vertical
open scoped BigOperators

structure Tile (p : Program) (a : Positions) (b : Fin 7) where
  geom : Geometry
  sound : GeometryOK geom original a (otherSlot a b)
  payment : Paid p geom (original a (otherSlot a b))

theorem tile_price (p : Program) (a : Positions) (b : Fin 7) (h : Fin 410)
    (ih : inputOK h.val) (tile : Tile p a b) :
    profileTotal p.row (profileOf (Catalogue.representative h) (rootSlot a b) a (otherSlot a b)) =
    bookValue tile.payment.data h := by
  exact (charged_group p.row p.member tile.geom a b h (Catalogue.representative h) original ih tile.sound).trans (tile.payment.correct h).symm

def merge (c d : Counts) : Counts :=
  ⟨sumRows c.marked d.marked,sumRows c.agree d.agree,sumRows c.mono d.mono⟩

theorem merge_price (c d : Counts) (h : Fin 410) :
    bookValue (merge c d) h = bookValue c h + bookValue d h := by
  simp only [merge,bookValue,sumRows_read,Nat.cast_add]
  ring

def emptyBook : Counts := ⟨[],[],[]⟩
def banking (s : List Counts) := s.foldr merge emptyBook

theorem banking_value (s : List Counts) (h : Fin 410) :
    bookValue (banking s) h = (s.map (fun v => bookValue v h)).sum := by
  induction s with
  | nil => simp [banking,emptyBook,bookValue,read]
  | cons c s ih => 
    change bookValue (merge c (banking s)) h = bookValue c h + (s.map (fun v => bookValue v h)).sum
    rw [merge_price,ih]

def boardBook (p : Program) (tile : ∀ a b,Tile p a b) : Counts :=
  banking (List.ofFn (fun a : Positions => banking (List.ofFn (fun b : Fin 7 => (tile a b).payment.data))))

theorem board_value (p : Program) (tile : ∀ a b,Tile p a b) (h : Fin 410) (ih : inputOK h.val) :
    rawTotal p.row (Catalogue.representative h) = bookValue (boardBook p tile) h := by
  rw [split_profiles,boardBook,banking_value,List.map_ofFn,List.sum_ofFn]
  apply Finset.sum_congr rfl
  intro a _
  rw [Function.comp_apply,banking_value,List.map_ofFn,List.sum_ofFn]
  apply Finset.sum_congr rfl
  intro b _
  exact tile_price p a b h ih (tile a b)

end HybridFiniteLift.HC.Vertical
#print axioms HybridFiniteLift.HC.Vertical.board_value


