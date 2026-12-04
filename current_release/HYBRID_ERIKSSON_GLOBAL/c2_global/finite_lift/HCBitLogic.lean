import HCSixCore
import HCPairBitData


namespace HybridFiniteLift.HC
set_option exponentiation.threshold 2048

def lane (t j : Fin 15) : Nat := ((pairLanes.getD t.val #[]).getD j.val 0)

def positionPair (a b : Fin 6) : Fin 15 :=
  ⟨(pairBit (min a.val b.val) (max a.val b.val))%15, Nat.mod_lt _ (by decide)⟩

def imagePair (w : Nat) (t : Fin 15) : Fin 15 :=
  positionPair (vertex6 w (lhs t)) (vertex6 w (rhs t))

theorem pair_decode : ∀ a b : Fin 6, a≠b →
    (lhs (positionPair a b)=a ∧ rhs (positionPair a b)=b) ∨
    (lhs (positionPair a b)=b ∧ rhs (positionPair a b)=a) := by decide

def laneCorrect (i : Nat) : Prop :=
  let r : Fin 720 := ⟨i%720,Nat.mod_lt _ (by decide)⟩
  ∀ t : Fin 15, (lane t (imagePair (rankedWords.getD r.val 0) t)).testBit r.val = true
instance (i : Nat) : Decidable (laneCorrect i) := by unfold laneCorrect; infer_instance

def disjointLanes (t : Fin 15) : Prop := ∀ i j : Fin 15, i≠j → lane t i &&& lane t j = 0
instance (t : Fin 15) : Decidable (disjointLanes t) := by unfold disjointLanes; infer_instance

theorem lanes_are_disjoint : ∀ t : Fin 15, disjointLanes t := by
  set_option maxRecDepth 200000 in
  set_option maxHeartbeats 0 in decide
theorem all_bits : ∀ i : Fin 720, allRanks.testBit i.val = true := by
  set_option maxRecDepth 200000 in
  set_option maxHeartbeats 0 in decide

theorem lane_bit (r : Fin 720) (t j : Fin 15) (ok : laneCorrect r.val) :
    (lane t j).testBit r.val = true ↔ imagePair (rankedWords.getD r.val 0) t = j := by
  let k := imagePair (rankedWords.getD r.val 0) t
  have yes : (lane t k).testBit r.val = true := by simpa only [k,laneCorrect,Nat.mod_eq_of_lt r.isLt] using ok t
  by_cases eq : k=j
  · subst j
    exact ⟨fun _ => rfl,fun _ => yes⟩
  · have zeros := congrArg (fun n : Nat => n.testBit r.val) (lanes_are_disjoint t k j eq)
    simp only [Nat.testBit_and,yes,Bool.true_and,Nat.zero_testBit] at zeros
    change _ ↔ k=j
    simp [zeros,eq]

def anyBits : List Nat → Nat
 | [] => 0
 | x::xs => x ||| anyBits xs

def allBits : List Nat → Nat
 | [] => allRanks
 | x::xs => x &&& allBits xs

theorem any_bits (xs : List Nat) (r : Fin 720) :
    (anyBits xs).testBit r.val = true ↔ ∃ x ∈ xs,x.testBit r.val=true := by
  induction xs with
  | nil => simp [anyBits]
  | cons h t ih => simp [anyBits,Nat.testBit_or,ih]

theorem all_bits_list (xs : List Nat) (r : Fin 720) :
    (allBits xs).testBit r.val = true ↔ ∀ x ∈ xs,x.testBit r.val=true := by
  induction xs with
  | nil => simp [allBits,all_bits]
  | cons h t ih => simp [allBits,Nat.testBit_and,ih]

def edgeLanes (src : Nat) (t : Fin 15) := anyBits (List.ofFn (fun j : Fin 15 =>
    if src.testBit j.val then lane t j else 0))

theorem edge_bit (src : Nat) (t : Fin 15) (r : Fin 720) (ok : laneCorrect r.val) :
    (edgeLanes src t).testBit r.val = true ↔ src.testBit (imagePair (rankedWords.getD r.val 0) t).val=true := by
  rw [edgeLanes,any_bits]
  constructor
  · rintro ⟨n,hn,hit⟩
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hn
    cases hj : src.testBit j.val
    · simp [hj] at hit
    · simp only [hj,if_true] at hit
      rw [(lane_bit r t j ok).mp hit]
      exact hj
  · intro yes
    let j := imagePair (rankedWords.getD r.val 0) t
    refine ⟨lane t j, List.mem_ofFn.mpr ⟨j,?_⟩,(lane_bit r t j ok).mpr rfl⟩
    simp only [j,yes,if_true]

def markLanes (src target : Nat) := allBits (List.ofFn (fun t : Fin 15 =>
    if target.testBit t.val then edgeLanes src t else (allRanks ^^^ (edgeLanes src t))))

theorem marks_bits (src target : Nat) (r : Fin 720) (ok : laneCorrect r.val) :
    (markLanes src target).testBit r.val = true ↔ ∀ t : Fin 15,
      src.testBit (imagePair (rankedWords.getD r.val 0) t).val = target.testBit t.val := by
  rw [markLanes,all_bits_list]
  have point (t : Fin 15) : ((if target.testBit t.val then edgeLanes src t else (allRanks ^^^ (edgeLanes src t)))).testBit r.val = true ↔
      src.testBit (imagePair (rankedWords.getD r.val 0) t).val = target.testBit t.val := by
    have q := edge_bit src t r ok
    cases ht : target.testBit t.val <;> cases he : (edgeLanes src t).testBit r.val <;>
      cases hs : src.testBit (imagePair (rankedWords.getD r.val 0) t).val <;>
      simp_all [Nat.testBit_xor,all_bits]
  constructor
  · intro h t
    exact (point t).mp (h _ (List.mem_ofFn.mpr ⟨t,rfl⟩))
  · intro h _ hx
    obtain ⟨t,rfl⟩ := List.mem_ofFn.mp hx
    exact (point t).mpr (h t)

end HybridFiniteLift.HC
#print axioms HybridFiniteLift.HC.marks_bits
