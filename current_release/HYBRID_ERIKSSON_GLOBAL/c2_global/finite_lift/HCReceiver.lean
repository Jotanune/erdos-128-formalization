import HCReceiverData
import HCBooks

namespace HybridFiniteLift.HC

set_option exponentiation.threshold 2048

def checkedEdges (i : Nat) : Prop :=
  ∀ t : Fin 15, edgeLanes (coreWords.getD i 0) t = (receiverEdges.getD i #[]).getD t.val 0

instance (i : Nat) : Decidable (checkedEdges i) := by unfold checkedEdges; infer_instance

def literalMark (i target : Nat) : Nat := allBits (List.ofFn (fun t : Fin 15 =>
    let e := (receiverEdges.getD i #[]).getD t.val 0
    if target.testBit t.val then e else (allRanks ^^^ e)))

def receive (i : Nat) : Bool := actual.all (fun q => decide (literalMark i q.rootCode =
  if i = owner q.rootCode then symMasks.getD i 0 else 0))

theorem received (i : Nat) (ok : checkedEdges i) (checked : receive i = true)
    (q : Recipe) (hq : q ∈ actual) : matchBook i q := by
  have c := of_decide_eq_true (List.all_eq_true.mp checked q hq)
  have changeBasis : markLanes (coreWords.getD i 0) q.rootCode = literalMark i q.rootCode := by
    unfold markLanes literalMark
    apply congrArg allBits
    apply congrArg List.ofFn
    funext t
    rw [ok t]
  exact changeBasis.trans c

end HybridFiniteLift.HC
#print axioms HybridFiniteLift.HC.received
