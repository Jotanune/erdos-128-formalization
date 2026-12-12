import Cubic.Check
import Operator.Uses
import Marginal.Fee

namespace L128.Bound23.Cubic
open Erdos128 Host Universal Price Lanes Cover Operator
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
universe u

theorem merge {qs rs : List Quote} (a : Granted.{u} qs) (b : Granted.{u} rs) :
    Granted.{u} (qs++rs) := by
  intro q hq
  rcases List.mem_append.mp hq with h|h
  · exact a q h
  · exact b q h

def early (s : Slab) (x : Lanes.Term) (y : Use) (qs : Array Quote) : Bool :=
  match qs[y.address]? with
  | none => false
  | some q =>
    decide (0 < y.factor ∧ s.panel.hosts=410 ∧ s.support.lo<s.support.hi ∧
      59/200 ≤ s.support.lo ∧ s.support.hi ≤ (q.lo:ℚ)/10000) &&
    each s.panel.nodes fun i =>
      (each 410 fun j => readCell x i j == 0) ||
      (each 410 fun j => q.lower.signed j == y.factor * readCell x i j)

def tagged (qs : Array Quote) (z : Axis) (s : Slab) (x : Lanes.Term) (y : Use) :=
  if s.support.key == "UpperA" && decide (x.ident < 1605) then early s x y qs else y.accept z s x qs

def links (qs : Array Quote) (z : Axis) (s : Slab) : List Lanes.Term → List Use → Bool
  | [], [] => true
  | x::xs, y::ys => tagged qs z s x y && links qs z s xs ys
  | _, _ => false

variable {qs : List Quote} {z : Axis} {s : Slab} {x : Lanes.Term} {y : Use}
    {xs : List Lanes.Term} {ys : List Use}

theorem early_payment (h : Granted.{u} qs) (he : early s x y qs.toArray = true)
    {V : Type u} [Fintype V] {G : SimpleGraph V} {w : V → ℝ}
    (tf : TriangleFree G) (hw : Normalized w) (ce : NoCheapHalf G w (23/1000))
    (hr : Holds s.support (density G w)) :
    0 ≤ valueAt s tf w x := by
  unfold early at he
  rw [List.getElem?_toArray] at he
  cases hq : qs[y.address]? with
  | none => rw [hq] at he;contradiction
  | some q =>
    rw [hq] at he
    simp only [Bool.and_eq_true,decide_eq_true_eq,each_iff,Bool.or_eq_true,beq_iff_eq] at he
    obtain ⟨⟨hf,ha,hb,hl,hu⟩,hp⟩ := he
    have hoy : (s.support.hi:ℝ) ≤ (((q.lo:ℚ)/10000:ℚ):ℝ) := Rat.cast_le.mpr hu
    have loy : ((59/200:ℚ):ℝ) ≤ s.support.lo := Rat.cast_le.mpr hl
    push_cast at hoy loy
    have hh := (h q (List.mem_of_getElem? hq)).2 tf hw ce (loy.trans hr.1) (hr.2.trans hoy)
    apply single_nodes tf w ha hb hr
    intro i hi
    rcases hp i hi with hz|hm
    · unfold bill
      exact le_of_eq (Finset.sum_eq_zero fun j hj => by
        rw [hz j (Finset.mem_range.mp hj),Int.cast_zero,mul_zero]).symm
    · apply single_scaled tf w (k:=y.factor) (by exact_mod_cast hf) _ hh
      intro j hj
      rw [hm j hj];push_cast;rfl

theorem paid_all (h : Granted.{u} qs) (hc : links qs.toArray z s xs ys = true) :
    Paid.{u} s xs := by
  induction xs generalizing ys with
  | nil => intro _ _ _ _ _ _ _ _ _ hm;contradiction
  | cons x xs ih =>
    cases ys with
    | nil => contradiction
    | cons y ys =>
      rw [links,Bool.and_eq_true] at hc
      intro _ _ _ _ tf hw ce hr a ha
      rcases List.mem_cons.mp ha with rfl|hm
      · have ht := hc.1
        unfold tagged at ht
        split at ht
        · exact early_payment h ht tf hw ce hr
        · exact quote_paid h.regular ht tf hw ce hr
      · exact ih hc.2 tf hw ce hr a hm

def belongs (s : Slab) (x : Lanes.Term) : Bool :=
  x.group == 4 &&
    if s.support.key = "UpperA" then decide (1445 ≤ x.ident ∧ x.ident < 1765)
    else if s.support.key = "Tail" then decide (1266 ≤ x.ident ∧ x.ident < 1346)
    else false

def Covers (s : Slab) (xs : List Lanes.Term) := Paid.{u} s (xs.filter (belongs s))

theorem Covers.append {s : Slab} {xs ys : List Lanes.Term}
    (a : Covers.{u} s xs) (b : Covers.{u} s ys) : Covers.{u} s (xs++ys) := by
  unfold Covers at *
  rw [List.filter_append]
  intro V _ G w tf hw ce hr x hx
  rcases List.mem_append.mp hx with hm|hm
  · exact a tf hw ce hr x hm
  · exact b tf hw ce hr x hm

theorem no_entries {s : Slab} {xs : List Lanes.Term}
    (h : xs.filter (belongs s) = []) : Covers.{u} s xs := by
  unfold Covers; rw [h]
  intro _ _ _ _ _ _ _ _ _ he;contradiction

end L128.Bound23.Cubic
#print axioms L128.Bound23.Cubic.Covers.append
#print axioms L128.Bound23.Cubic.paid_all
