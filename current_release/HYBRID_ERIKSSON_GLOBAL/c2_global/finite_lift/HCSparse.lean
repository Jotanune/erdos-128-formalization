import HCCoverSearch

namespace HybridFiniteLift.HC

open scoped BigOperators

def place (word : Nat) (i : Positions) : Positions :=
  ⟨(word >>> (3*i.val)) % 8,Nat.mod_lt _ (by decide)⟩

def orderOf (d u : Nat) (hl : ∀ i, place u (place d i) = i) (hr : ∀ i, place d (place u i) = i) :
    Equiv.Perm Positions := ⟨place d,place u,hl,hr⟩

def known (orders : List (Equiv.Perm Positions)) (s : Positions → Positions) : Bool :=
  orders.any (fun e => decide (∀ i, s i = e i))

theorem known_mem (orders : List (Equiv.Perm Positions)) (p : Equiv.Perm Positions)
    (h : known orders p = true) : p ∈ orders := by
  obtain ⟨e,he,eq⟩ := List.any_eq_true.mp h
  have point : ∀ i, p i = e i := of_decide_eq_true eq
  have same := Equiv.ext point
  exact same ▸ he

theorem sparse_total (q : Recipe) (G : TFGraph Positions) (orders : List (Equiv.Perm Positions))
    (cover : traverse q G (known orders) 8 (fun _ => 0) = true) :
    rawTotal q G = ∑ p ∈ orders.toFinset, tick q G (fun j => p (slots j)) := by
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro p _ hp
  have noMark : mark q G (fun i => p (pos6 i)) = false := by
    cases hm : mark q G (fun i => p (pos6 i))
    · rfl
    · exfalso
      have k := traverse_sound q G (known orders) p hm 8 (by decide) (fun _ => 0)
        (fun i hi => by omega) cover
      exact hp (List.mem_toFinset.mpr (known_mem orders p k))
  change (if mark q G (fun i => p (pos6 i)) then _ else 0) = 0
  rw [noMark]
  rfl

end HybridFiniteLift.HC
#print axioms HybridFiniteLift.HC.sparse_total
