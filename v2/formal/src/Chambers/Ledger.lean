import Chambers.Features

/-! The two disjoint pairs are independently sampled conditionally on the
roots. Their mixed moments are the products in the table of the ticket. -/
namespace L128.Bound23.Price.Chambers
open Erdos128 Host Flags Universal Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000
universe u

variable {V : Type u} [Fintype V] {G : SimpleGraph V} {w : V → ℝ} {s : Shape}

def segment (x : ℝ) (r : Term) : ℝ := (1-x)*r.l + x*r.h

def liftRow (s : Shape) (x : ℝ) (r : Term) (u v : Pair) : ℝ :=
  segment x r * ((feature s u r.a:ℝ) * (feature s v r.b:ℝ))

def spread (s : Shape) (x : ℝ) (rs : List Term) (u v : Pair) : ℝ :=
  (rs.map fun r => liftRow s x r u v).sum

lemma spread_eq (f : Ticket) (x : ℝ) (u v : Pair) :
    spread f.shape x f.table u v =
    (1-x)*f.base u v false + x*f.base u v true := by
  unfold spread Ticket.base
  induction f.table with
  | nil => simp
  | cons r rs ih =>
    simp only [List.map_cons,List.sum_cons,Int.cast_add,Int.cast_mul]
    rw [ih]
    simp only [liftRow,segment,Bool.false_eq_true,if_false,if_true]
    ring

def twin (w : V → ℝ) := Flags.productLaw (Flags.productLaw w w) (Flags.productLaw w w)

lemma lift_mean (hs : s.Valid) (hw : Normalized w) (G : SimpleGraph V)
    (r : ℕ → V) (x : ℝ) (v : Term) :
    lawMean (twin w) (fun u => liftRow s (s.time (density G w)) v
      (observation s G r u.1) (observation s G r u.2)) =
    (toll s)^2 * val (estimate s G w r x) v.poly := by
  change lawMean (Flags.productLaw (Flags.productLaw w w) (Flags.productLaw w w)) (fun u =>
    segment (s.time (density G w)) v *
      (reading s G r v.a u.1 * reading s G r v.b u.2)) = _
  rw [lawMean_smul,Flags.independent _ _ (reading s G r v.a) (reading s G r v.b),
      feature_mean hs hw G r x, feature_mean hs hw G r x]
  simp only [Term.poly,val_cons,val_nil,Mon.times_val,Int.cast_sub,segment,eval_t]
  have e : (estimate s G w r x).t = s.time (density G w) := rfl
  rw [e]
  ring

lemma spread_mean (hs : s.Valid) (hw : Normalized w) (G : SimpleGraph V)
    (r : ℕ → V) (x : ℝ) (rs : List Term) :
    lawMean (twin w) (fun u => spread s (s.time (density G w)) rs
      (observation s G r u.1) (observation s G r u.2)) =
    (toll s)^2 * val (estimate s G w r x) (rs.flatMap Term.poly) := by
  induction rs with
  | nil =>
    simp only [spread,List.map_nil,List.sum_nil,List.flatMap_nil,val_nil,mul_zero,
      lawMean,sum_const_zero]
  | cons l ls ih =>
    simp only [spread,List.map_cons,List.sum_cons] at ih ⊢
    rw [lawMean_add,lift_mean hs hw G r x,ih,List.flatMap_cons,val_append,mul_add]

end
end L128.Bound23.Price.Chambers
#print axioms L128.Bound23.Price.Chambers.spread_mean
