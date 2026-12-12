import Fork.LLine
import Fork.HLine
import Fork.Diagonal

namespace L128.Bound23.Price.Fork
open Host
set_option maxHeartbeats 1500000

structure Two where
  A : Table
  h : List HLine
  i : List Relation
  H : Majorant
  l : List LLine
  j : List Relation
  L : Majorant

def Two.test (t : Two) :=
  t.H.test 14 (atM t.A) (t.h.flatMap HLine.list ++ t.i.flatMap Relation.list) &&
  t.L.test 14 (atM t.A) (t.l.flatMap LLine.list ++ t.j.flatMap Relation.list)

theorem Two.sound {t : Two} {z : Pole} (ht : t.test=true) (hz : z.Heavy ∨ z.Light) :
    0 ≤ form 14 z.lift (atM t.A) := by
  rw [test,Bool.and_eq_true] at ht
  rcases hz with hh|hl
  · apply Majorant.sound ht.1
    rw [price_append]
    exact add_nonneg (price_join _ _ _ _ (HLine.satisfied hh)) (relations_nonneg _ _)
  · apply Majorant.sound ht.2
    rw [price_append]
    exact add_nonneg (price_join _ _ _ _ (LLine.satisfied hl)) (relations_nonneg _ _)

end L128.Bound23.Price.Fork
#print axioms L128.Bound23.Price.Fork.Two.sound
