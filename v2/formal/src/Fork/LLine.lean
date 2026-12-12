import Fork.Relations

namespace L128.Bound23.Price.Fork
open Host
set_option maxHeartbeats 2400000

inductive LLine where
  | corner (w : ℕ) (x : Line) (c : ℤ)
  | pad (w : ℕ) (x : Line)

def LLine.list : LLine → List Outer
  | .corner w x c =>
    let v := poly x ⟨0,1,0,0⟩
    [⟨6000*w,e14 10,poly x x⟩,⟨-276*w,e14 0,poly x x⟩,
      ⟨-1218*w,e14 1,poly x x⟩,⟨-299*w,e14 4,poly x x⟩,
      ⟨12000*w*c,e14 12,v⟩,⟨-3540*w*c,e14 0,v⟩,
      ⟨6000*w*c*c,e14 12,e14 1⟩,⟨-1770*w*c*c,e14 0,e14 1⟩]
  | .pad w x => [⟨-6000*w,e14 1,poly x x⟩]

theorem LLine.satisfied {z : Pole} (h : z.Light) (x : LLine) :
    0 ≤ price 14 z.lift x.list := by
  cases x with
  | corner w x c =>
    have hh := mul_nonneg (Nat.cast_nonneg (α:=ℝ) w) (h.gap (x.dot z) c)
    have hs : (Line.mk 0 1 0 0).dot z=z.d := by simp [Line.dot]
    apply le_trans hh
    apply le_of_eq
    simp (disch := decide) only [list,price,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      Outer.evalAt,e14,eval_unit,Pole.lift,poly_eval,hs,Pole.L]
    push_cast
    ring
  | pad w x =>
    have hh := mul_nonneg (Nat.cast_nonneg (α:=ℝ) w) (mul_nonneg (neg_nonneg.mpr h.side) (sq_nonneg (x.dot z)))
    simp (disch := decide) only [list,price,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      Outer.evalAt,e14,eval_unit,Pole.lift,poly_eval]
    push_cast
    linarith only [hh]

end L128.Bound23.Price.Fork
#print axioms L128.Bound23.Price.Fork.LLine.satisfied
