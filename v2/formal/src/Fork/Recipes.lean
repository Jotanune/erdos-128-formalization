import Fork.Keep
import Fork.Anchor

namespace L128.Bound23.Price.Fork
open Erdos128 Host Universal Curve.Reserve
set_option maxHeartbeats 1500000

inductive Recipe where
  | quota (a : Supply) (z : Boost) (free : Bool)
  | even (a : Supply)
  | joint (a : Anchor)
  | fixed (t : Blend)
  | kept (t : Blend) (z : Boost)
  | top (z : Boost)
  | bottom (z : Boost)

namespace Recipe

def test (s : Stamp) (small up : Bool) (p : Blend) : Recipe → Bool
  | .quota a z free => a.test s up p small && z.valid s && (!free || independent s a.v)
  | .even a => a.test s up p small
  | .joint a => a.test s small up p
  | .fixed t => up && keepTest s p t
  | .kept t z => up && keepTest s p t && z.valid s
  | .top z => up && z.valid s
  | .bottom z => !up && z.valid s

def clauses (s : Stamp) (small up : Bool) (p : Blend) : Recipe → List Monomial
  | .quota a z free => a.stock s up p (z.factor small up p) free
  | .even a => a.even s p
  | .joint a => a.charge s up p
  | .fixed t => retainAll s p t
  | .kept t z => retainOne s p t (z.factor small up p)
  | .top z => basic s p (z.factor small up p)
  | .bottom z => light s p (z.factor small up p)

universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V} {w : V → ℝ}
variable {r : ℕ → V} {s : Stamp} {small up : Bool} {p : Blend} {x : Recipe}

theorem correct (bcl : Selection.Partitions.{u})
    (h : Directed G w r s small up p) (hc : x.test s small up p=true) :
    0 ≤ total s G w r (x.clauses s small up p) := by
  cases x with
  | quota a z free =>
    simp only [test,Bool.and_eq_true] at hc
    apply Supply.stock_valid h hc.1.1 bcl hc.1.2
    intro he
    simpa only [he,Bool.not_true,Bool.false_or] using hc.2
  | even a => exact Supply.even_valid h hc
  | joint a => exact Anchor.valid h hc bcl
  | fixed t =>
    simp only [test,Bool.and_eq_true] at hc
    have hu := hc.1
    subst up
    exact retainAll_valid h hc.2
  | kept t z =>
    simp only [test,Bool.and_eq_true] at hc
    have hu := hc.1.1
    subst up
    exact retainOne_valid h hc.1.2 hc.2
  | top z =>
    simp only [test,Bool.and_eq_true] at hc
    have hu := hc.1
    subst up
    exact basic_valid h hc.2
  | bottom z =>
    simp only [test,Bool.and_eq_true,Bool.not_eq_true'] at hc
    have hu := hc.1
    subst up
    exact light_valid h hc.2

end Recipe

structure RuleLine where
  flip : Bool
  fee : ℕ
  action : Recipe

namespace RuleLine

def pieces (s : Stamp) (small up : Bool) (p : Blend) (l : RuleLine) :=
  l.action.clauses s small (up != l.flip) (orient p l.flip)

def test (s : Stamp) (small up : Bool) (p : Blend) (l : RuleLine) :=
  l.action.test s small (up != l.flip) (orient p l.flip) &&
    (l.pieces s small up p).all (Monomial.good l.fee)

def charges (s : Stamp) (small up : Bool) (p : Blend) (l : RuleLine) :=
  (l.pieces s small up p).map (Monomial.outer l.fee)

universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V} {w : V → ℝ}
variable {r : ℕ → V} {s : Stamp} {small up : Bool} {p : Blend} {l : RuleLine}

theorem correct (bcl : Selection.Partitions.{u}) (h : Directed G w r s small up p)
    (hc : l.test s small up p=true) :
    0 ≤ price s.n (s.law G w r) (l.charges s small up p) := by
  rw [test,Bool.and_eq_true] at hc
  exact Monomial.paid hc.2 (Recipe.correct bcl (h.rev l.flip) hc.1)

theorem charged (bcl : Selection.Partitions.{u}) (h : Directed G w r s small up p)
    {xs : List RuleLine} (hc : xs.all (test s small up p)=true) :
    0 ≤ price s.n (s.law G w r) (xs.flatMap (charges s small up p)) := by
  induction xs with
  | nil => simp [price]
  | cons x xs ih =>
    rw [List.all_cons,Bool.and_eq_true] at hc
    rw [List.flatMap_cons,price_append]
    exact add_nonneg (correct bcl h hc.1) (ih hc.2)

end RuleLine
end L128.Bound23.Price.Fork
#print axioms L128.Bound23.Price.Fork.Recipe.correct
#print axioms L128.Bound23.Price.Fork.RuleLine.charged
