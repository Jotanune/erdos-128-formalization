import Accord.Sound

namespace L128.Bound23.Lanes.Accord
open Erdos128 Host Universal Cover
variable {b : Board} {s : Slab} {p : Scale} {xs : List Term} {hs : List Claim}

def selected (xs : List Term) : List Term :=
  xs.filter (fun x => decide (x.group < 3))

def allClaims (b : Board) (s : Slab) (p : Scale) : List Term → List Claim → Bool
  | [], [] => true
  | x::xs, h::hs => h.check b s p x && allClaims b s p xs hs
  | _, _ => false

def audit (b : Board) (s : Slab) (p : Scale) (xs : List Term) (hs : List Claim) : Bool :=
  p.valid s && allClaims b s p (selected xs) hs && decide (((selected xs).map target).sum = s.a)

def count (n : ℕ) (xs : List Term) : ℕ :=
  (xs.filter (fun x => decide (x.group = n))).length

def inventory (xs : List Term) : ℕ × ℕ × ℕ := (count 0 xs,count 1 xs,count 2 xs)

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {w : V → ℝ}

theorem allClaims_sound (hb : b.Valid) (hc : s.test = true) (hp : p.valid s = true)
    (hx : allClaims b s p xs hs = true) (tf : TriangleFree G) (hw : Normalized w)
    (hr : Holds s.active (density G w)) :
    (((xs.map target).sum:ℤ):ℝ) * density G w ≤ (xs.map (valueAt s tf w)).sum := by
  induction xs generalizing hs with
  | nil => simp
  | cons x xs ih =>
    cases hs with
    | nil => simp [allClaims] at hx
    | cons h hs =>
      rw [allClaims,Bool.and_eq_true] at hx
      simp only [List.map_cons,List.sum_cons,Int.cast_add,add_mul]
      exact add_le_add (Claim.sound hb hc hp hx.1 tf hw hr) (ih hx.2)

theorem audit_sound (hb : b.Valid) (hc : s.test = true) (hx : audit b s p xs hs = true)
    (tf : TriangleFree G) (hw : Normalized w) (hr : Holds s.active (density G w)) :
    (s.a:ℝ) * density G w ≤ ((selected xs).map (valueAt s tf w)).sum := by
  simp only [audit,Bool.and_eq_true,decide_eq_true_eq] at hx
  have H := allClaims_sound hb hc hx.1.1 hx.1.2 tf hw hr
  rw [hx.2] at H
  exact H

end L128.Bound23.Lanes.Accord
#print axioms L128.Bound23.Lanes.Accord.audit_sound

