import HCBitLogic
import HCSupportCore

namespace HybridFiniteLift.HC

open scoped BigOperators

theorem mark_pairs {V : Type*} (q : Recipe) (G : TFGraph V) (r : Fin 6 → V) :
    mark q G r = true ↔ ∀ t : Fin 15, G.edge (r (lhs t)) (r (rhs t)) = q.rootCode.testBit t.val := by
  constructor
  · intro hm t
    have e : ∀ i j : Fin 6,i<j → G.edge (r i) (r j) = expectedEdge q i j := of_decide_eq_true hm
    simpa only [expectedEdge,slot_bit] using e _ _ (slot_order t)
  · intro h
    apply decide_eq_true
    intro i j ij
    obtain ⟨t,rfl,rfl⟩ := find_slot i j ij
    simpa only [expectedEdge,slot_bit] using h t

def coreConsistent (m u : Nat) : Prop :=
  ∀ t : Fin 15, Catalogue.raw 6 m (lhs t) (rhs t) = u.testBit t.val

instance (m u : Nat) : Decidable (coreConsistent m u) := by unfold coreConsistent; infer_instance

theorem edge_bit_rep (m u : Nat) (hv : Catalogue.matrixValid 6 m) (consistent : coreConsistent m u)
    (a b : Fin 6) (ne : a≠b) : Catalogue.raw 6 m a b = u.testBit (positionPair a b).val := by
  have x := consistent (positionPair a b)
  rcases pair_decode a b ne with ⟨h,j⟩|⟨h,j⟩
  · simpa only [h,j] using x
  · rw [h,j] at x
    exact (hv.1 a b).trans x

theorem rank_is_marked (q : Recipe) (m u : Nat) (hv : Catalogue.matrixValid 6 m)
    (consistent : coreConsistent m u) (r : Fin 720) (rOK : rankCorrect r.val) (lOK : laneCorrect r.val) :
    mark q (Catalogue.decode 6 m hv) (unrank 6 r) = true ↔ (markLanes u q.rootCode).testBit r.val = true := by
  rw [mark_pairs,marks_bits _ _ _ lOK]
  have rv (i : Fin 6) : unrank 6 r i = vertex6 (rankedWords.getD r.val 0) i := by
    rw [unrank_apply]
    symm
    simpa only [Nat.mod_eq_of_lt (show r.val < 720 from r.isLt)] using rOK i
  have eq (t : Fin 15) : (Catalogue.decode 6 m hv).edge (unrank 6 r (lhs t)) (unrank 6 r (rhs t)) =
      u.testBit (imagePair (rankedWords.getD r.val 0) t).val := by
    have ne : (unrank 6 r) (lhs t) ≠ (unrank 6 r) (rhs t) :=
      (unrank 6 r).injective.ne (ne_of_lt (slot_order t))
    simpa only [imagePair,←rv] using edge_bit_rep m u hv consistent _ _ ne
  simp only [eq]

def matchBook (coreIndex : Nat) (q : Recipe) : Prop :=
  markLanes (coreWords.getD coreIndex 0) q.rootCode =
    if coreIndex = owner q.rootCode then symMasks.getD coreIndex 0 else 0
instance (h : Nat) (q : Recipe) : Decidable (matchBook h q) := inferInstanceAs (Decidable (_ = _))

def listBook (k j : Nat) : Prop :=
  let r : Fin 720 := ⟨j%720,Nat.mod_lt _ (by decide)⟩
  (symMasks.getD k 0).testBit r.val = decide (r ∈ own k)
instance (k j : Nat) : Decidable (listBook k j) := by unfold listBook; infer_instance

theorem marks_are_listed (q : Recipe) (k m : Nat) (hv : Catalogue.matrixValid 6 m)
    (consistent : coreConsistent m (coreWords.getD k 0)) (r : Fin 720)
    (rOK : rankCorrect r.val) (lOK : laneCorrect r.val) (mOK : matchBook k q) (bOK : listBook k r.val) :
    mark q (Catalogue.decode 6 m hv) (unrank 6 r) = true ↔ r ∈ sparseList q k := by
  rw [rank_is_marked q m _ hv consistent r rOK lOK]
  have hd : (symMasks.getD k 0).testBit r.val = decide (r ∈ own k) := by
    simpa only [listBook,Nat.mod_eq_of_lt (show r.val < 720 from r.isLt)] using bOK
  rw [show markLanes (coreWords.getD k 0) q.rootCode = _ from mOK]
  by_cases same : k=owner q.rootCode
  · simp only [sparseList,if_pos same,hd,decide_eq_true_eq]
  · simp [same,sparseList]

end HybridFiniteLift.HC
#print axioms HybridFiniteLift.HC.marks_are_listed
