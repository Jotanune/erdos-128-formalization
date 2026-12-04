import HCBitPrice

namespace HybridFiniteLift.HC

set_option exponentiation.threshold 2048

def maskFrom : List (Fin 720) → Nat
 | [] => 0
 | i::xs => 2^i.val ||| maskFrom xs

theorem mask_members (xs : List (Fin 720)) (r : Fin 720) :
    (maskFrom xs).testBit r.val = true ↔ r ∈ xs := by
  induction xs with
  | nil => simp [maskFrom]
  | cons a t ih =>
    simp only [maskFrom,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_two_pow,decide_eq_true_eq,List.mem_cons,ih]
    constructor
    · rintro (h|h)
      · left; apply Fin.ext; omega
      · exact Or.inr h
    · rintro (h|h)
      · subst r; exact Or.inl (by simp)
      · exact Or.inr h

theorem stored_masks : ∀ k : Fin 38, symMasks.getD k.val 0 = maskFrom (own k.val) := by
  set_option maxRecDepth 200000 in
  set_option maxHeartbeats 0 in decide

theorem book_indices (k : Fin 38) (r : Fin 720) : listBook k.val r.val := by
  have formula := mask_members (own k.val) r
  let x : Fin 720 := ⟨r.val%720,Nat.mod_lt _ (by decide)⟩
  have ex : x=r := Fin.ext (Nat.mod_eq_of_lt r.isLt)
  change (symMasks.getD k.val 0).testBit x.val = decide (x ∈ own k.val)
  rw [ex,stored_masks]
  cases h : (maskFrom (own k.val)).testBit r.val
  · have off : r ∉ own k.val := by simpa only [h,Bool.false_eq_true,false_iff] using formula
    simp [off]
  · have on : r ∈ own k.val := formula.mp h
    simp [on]

def marksAt (k : Nat) : Bool := actual.all (fun q => decide (matchBook k q))

theorem from_marksAt (k : Nat) (ok : marksAt k=true) (q : Recipe) (hq : q∈actual) : matchBook k q :=
  of_decide_eq_true (List.all_eq_true.mp ok q hq)

theorem all_core_pairs : ∀ k : Fin 38,
    coreConsistent (coreMatrices.getD k.val 0) (coreWords.getD k.val 0) := by
  set_option maxRecDepth 200000 in
  set_option maxHeartbeats 0 in decide

theorem all_core_valid : ∀ k : Fin 38, Catalogue.matrixValid 6 (coreMatrices.getD k.val 0) := by
  set_option maxRecDepth 200000 in
  set_option maxHeartbeats 0 in decide

end HybridFiniteLift.HC
#print axioms HybridFiniteLift.HC.book_indices
