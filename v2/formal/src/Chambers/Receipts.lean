import Chambers.Read

namespace L128.Bound23.Price.Chambers
open Erdos128 Host
set_option maxHeartbeats 1300000

def receipt (n : ℕ) (west : Bool) (v : Ticket) (c : Evidence) : Bool :=
  v.shape.roots == n && v.shape.west == west && v.shape.test && c.test v

structure Accept (n : ℕ) (west : Bool) (v : Ticket) : Prop where
  roots : v.shape.roots = n
  side : v.shape.west = west
  valid : v.shape.Valid
  safe : Sound v

theorem receipt_ok {n : ℕ} {west : Bool} {v : Ticket} {c : Evidence}
    (h : receipt n west v c = true) : Accept n west v := by
  simp only [receipt,Bool.and_eq_true,beq_iff_eq] at h
  exact ⟨h.1.1.1,h.1.1.2,Shape.checked h.1.2,c.correct _ h.2⟩

def Certified (n : ℕ) (west : Bool) (f : ℕ → Ticket) (l h : ℕ) : Prop :=
  ∀ i, l ≤ i → i < h → Accept n west (f i)

def batch (n : ℕ) (west : Bool) (f : ℕ → Ticket) (l h : ℕ) (cs : Array Evidence) :=
  each (h-l) fun j => receipt n west (f (l+j)) (cs[j]?.getD default)

theorem batch_ok {n : ℕ} {west : Bool} {f : ℕ → Ticket} {l h : ℕ} {cs : Array Evidence}
    (hh : batch n west f l h cs = true) : Certified n west f l h := by
  intro i hi hj
  rw [← Nat.add_sub_of_le hi]
  apply receipt_ok (c:=cs[i-l]?.getD default)
  exact (each_iff.mp hh) (i-l) (by omega)

theorem Certified.join {n : ℕ} {west : Bool} {f : ℕ → Ticket} {l m h : ℕ}
    (a : Certified n west f l m) (b : Certified n west f m h) :
    Certified n west f l h := by
  intro i hi hj
  by_cases e : i < m
  · exact a i hi e
  · exact b i (Nat.le_of_not_gt e) hj

end L128.Bound23.Price.Chambers
#print axioms L128.Bound23.Price.Chambers.batch_ok
