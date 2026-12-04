import HCRank

namespace HybridFiniteLift.HC

def lhs (t : Fin 15) : Fin 6 :=
  #[0,0,0,0,0,1,1,1,1,2,2,2,3,3,4].getD t.val 0

def rhs (t : Fin 15) : Fin 6 :=
  #[1,2,3,4,5,2,3,4,5,3,4,5,4,5,5].getD t.val 0

theorem slot_order : ∀ t : Fin 15, lhs t < rhs t := by decide
theorem slot_bit : ∀ t : Fin 15, pairBit (lhs t).val (rhs t).val = t.val := by decide
theorem find_slot : ∀ i j : Fin 6, i<j → ∃ t : Fin 15, lhs t = i ∧ rhs t = j := by decide

def upperWord {V : Type*} (G : TFGraph V) (r : Fin 6 → V) : Nat :=
  Catalogue.pack 15 (fun t => G.edge (r (lhs t)) (r (rhs t)))

def compactRoot (q : Recipe) : Nat := Catalogue.pack 15 (fun t => q.rootCode.testBit t.val)

theorem compact_actual (q : Recipe) (h : q ∈ actual) : compactRoot q = q.rootCode := by
  simp only [actual,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst q <;> decide

theorem mark_iff {V : Type*} (q : Recipe) (G : TFGraph V) (r : Fin 6 → V) :
    mark q G r = true ↔ upperWord G r = compactRoot q := by
  change decide (∀ i j : Fin 6, i<j → G.edge (r i) (r j) = expectedEdge q i j) = true ↔ _
  constructor
  · intro hm
    have e := of_decide_eq_true hm
    apply congrArg (Catalogue.pack 15)
    funext t
    have v := e (lhs t) (rhs t) (slot_order t)
    simpa only [expectedEdge,slot_bit] using v
  · intro c
    apply decide_eq_true
    intro i j ij
    obtain ⟨t,rfl,rfl⟩ := find_slot i j ij
    have e := congrArg (fun z : Nat => z.testBit t.val) c
    simpa only [upperWord,compactRoot,Catalogue.pack_bit,expectedEdge,slot_bit] using e

theorem marked_actual {V : Type*} (q : Recipe) (hq : q ∈ actual) (G : TFGraph V) (r : Fin 6 → V) :
    mark q G r = true ↔ upperWord G r = q.rootCode := by
  rw [mark_iff, compact_actual q hq]

end HybridFiniteLift.HC
#print axioms HybridFiniteLift.HC.marked_actual
