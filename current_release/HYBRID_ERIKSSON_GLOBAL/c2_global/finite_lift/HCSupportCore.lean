import HCSupportData
import HCBoard

namespace HybridFiniteLift.HC

open scoped BigOperators

theorem actual_owner (q : Recipe) (hq : q ∈ actual) : owner q.rootCode ≠ 38 := by
  simp only [actual,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst q <;> decide

def supportOK (k : Nat) (row : Array Nat) (j : Nat) : Prop :=
  let r : Fin 720 := ⟨j%720,Nat.mod_lt _ (by decide)⟩
  owner (row.getD r.val 0) = if r ∈ own k then k else 38
instance (k : Nat) (row : Array Nat) (j : Nat) : Decidable (supportOK k row j) := by
  unfold supportOK
  infer_instance

def sparseList (q : Recipe) (k : Nat) : List (Fin 720) :=
  if k = owner q.rootCode then own k else []

theorem sparse_covers (q : Recipe) (hq : q ∈ actual) (k : Nat) (row : Array Nat)
    (support : ∀ r : Fin 720, supportOK k row r.val) :
    ∀ r : Fin 720, row.getD r.val 0 = q.rootCode → r ∈ (sparseList q k).toFinset := by
  intro r hr
  have formula : owner (row.getD r.val 0) = if r ∈ own k then k else 38 := by
    simpa only [supportOK,Nat.mod_eq_of_lt r.isLt] using support r
  rw [hr] at formula
  by_cases hm : r ∈ own k
  · rw [if_pos hm] at formula
    simp [sparseList,formula,hm]
  · rw [if_neg hm] at formula
    exact False.elim (actual_owner q hq formula)

def collapsedPrice (q : Recipe) (v : Nat) : Int :=
  ∑ r∈(sparseList q (coreIx v).val).toFinset, tickFromWord q ((rootImage v).getD r.val 0)
      (rankedWords.getD r.val 0) (xMask v) (yMask v) (tailEdge v)

theorem one_collapsed (q : Recipe) (hq : q ∈ actual) (whole v : Nat)
    (hw : Catalogue.matrixValid 8 whole) (hv : Catalogue.matrixValid 6 (rootMatrix v))
    (a : Positions) (b : Fin 7) (cell : boardOK whole v a b)
    (ranks : ∀ i : Fin 720, rankCorrect i.val)
    (images : ∀ r : Fin 720, imagesCorrect (rootMatrix v) (rootImage v) r.val)
    (support : ∀ r : Fin 720, supportOK (coreIx v).val (rootImage v) r.val) :
    profileTotal q (profileOf (Catalogue.decode 8 whole hw) (rootSlot a b) a (otherSlot a b)) =
      collapsedPrice q v :=
  (board_price q hq whole v hw hv a b cell ranks images).trans
    (sparse_ranks q _ _ _ _ _ (sparse_covers q hq _ _ support))

end HybridFiniteLift.HC
#print axioms HybridFiniteLift.HC.one_collapsed
