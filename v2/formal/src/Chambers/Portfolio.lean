import Chambers.Links

namespace L128.Bound23.Price.Chambers
open Erdos128 Host Universal Universal.Terminal Cover
set_option maxHeartbeats 1300000
universe u

def ordinal (xs : List Lanes.Term) (i : ℕ) :=
  xs[i]?.getD ⟨0,0,false,0,1,0⟩

def conforms (s : Sheet) (b : Bool) (ts : ℕ → Ticket) (c : Array ℕ) (xs : List Lanes.Term)
    (l h : ℕ) : Bool :=
  each (h-l) fun j =>
    let i := l+j
    check s b (ordinal xs i) (ts i).cook (c[i]?.getD 0)

def Accounts (s : Sheet) (b : Bool) (ts : ℕ → Ticket) (c : Array ℕ)
    (xs : List Lanes.Term) (l h : ℕ) : Prop :=
  ∀ i, l ≤ i → i < h → check s b (ordinal xs i) (ts i).cook (c[i]?.getD 0) = true

variable {s : Sheet} {b : Bool} {ts : ℕ → Ticket} {c : Array ℕ} {xs : List Lanes.Term}
  {l m h : ℕ}

theorem certify (hh : conforms s b ts c xs l h = true) : Accounts s b ts c xs l h := by
  intro i hi hj
  rw [← Nat.add_sub_of_le hi]
  exact (each_iff.mp hh) (i-l) (by omega)

theorem Accounts.join (a : Accounts s b ts c xs l m) (d : Accounts s b ts c xs m h) :
    Accounts s b ts c xs l h := by
  intro i hi hj
  by_cases e : i < m
  · exact a i hi e
  · exact d i (by omega) hj

theorem ordinal_mem {x : Lanes.Term} (h : x ∈ xs) :
    ∃ i < xs.length, x = ordinal xs i := by
  obtain ⟨i,hi,e⟩ := List.mem_iff_getElem.mp h
  exact ⟨i,hi,by simp [ordinal,hi,e]⟩

theorem closureB (a : Proof 0 410 s) (d : Certified 4 true ts 0 h)
    (q : Accounts s true ts c xs 0 h) (e : xs.length = h) :
    Paid.{u} West.slab xs := by
  intro V _ G w tf hw ce hr x hx
  obtain ⟨i,hi,rfl⟩ := ordinal_mem hx
  rw [e] at hi
  exact paidB a (d i (Nat.zero_le _) hi) (q i (Nat.zero_le _) hi) tf hw ce hr

theorem closureC (bcl : Selection.Partitions.{u}) (a : Proof 0 410 s)
    (d : Certified 4 false ts 0 h) (q : Accounts s false ts c xs 0 h) (e : xs.length = h) :
    Paid.{u} Central.slab xs := by
  intro V _ G w tf hw ce hr x hx
  obtain ⟨i,hi,rfl⟩ := ordinal_mem hx
  rw [e] at hi
  exact paidC bcl a (d i (Nat.zero_le _) hi) (q i (Nat.zero_le _) hi) tf hw ce hr

def belongs (s : Slab) (x : Lanes.Term) : Bool :=
  x.group == 4 &&
  if s.support.key == "West" then decide (2842 ≤ x.ident ∧ x.ident < 2996)
  else if s.support.key == "Central" then decide (29 ≤ x.ident ∧ x.ident < 35)
  else false

end L128.Bound23.Price.Chambers
#print axioms L128.Bound23.Price.Chambers.closureB
#print axioms L128.Bound23.Price.Chambers.closureC
