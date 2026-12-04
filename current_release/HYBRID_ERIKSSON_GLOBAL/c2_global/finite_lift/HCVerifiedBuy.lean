import HCVerticalEval

namespace HybridFiniteLift.HC.Vertical

structure Program where
  row : Recipe
  member : row ∈ actual
  tree : Decision
  bit_check : ∀ i : Fin 64,decisionBit tree i.val=row.positiveMasks.testBit i.val
  orders : List Nat
  orders_ok : orders=words row

structure Counts where
  marked : List Nat
  agree : List Nat
  mono : List Nat
deriving DecidableEq

def makeCounts (events : List Events) : Counts :=
  ⟨track events Events.marked,track events Events.agree,track events Events.mono⟩

def bookValue (c : Counts) (h : Fin 410) : Int :=
  320000*(read c.mono h.val : Int)-29851*(read c.marked h.val : Int)+
     289664*(2*(read c.agree h.val : Int)-(read c.marked h.val : Int))

structure Paid (p : Program) (d : Geometry) (edge : Nat) where
  data : Counts
  correct : ∀ h : Fin 410, bookValue data h = allScores (eventStream p.row d edge) h

def certify (p : Program) (d : Geometry) (edge a : Nat) (ones : List Nat) (c : Counts)
    (active : a=classLane d (ownerFin p.row)) (select : p.orders.map (agreeWord p.tree d a) = ones)
    (counter : makeCounts (scalarEvents a edge ones)=c) : Paid p d edge := by
  refine ⟨c,fun h => ?_⟩
  rw [←counter]
  exact priced_agrees p.row p.tree p.bit_check d edge a active ones p.orders h p.orders_ok select

end HybridFiniteLift.HC.Vertical
#print axioms HybridFiniteLift.HC.Vertical.certify
