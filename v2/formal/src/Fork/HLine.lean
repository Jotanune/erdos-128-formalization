import Fork.Relations

namespace L128.Bound23.Price.Fork
open Host
set_option maxHeartbeats 2400000

def slope : Line := ⟨0,1,0,0⟩

inductive HLine where
  | single (w : ℕ) (x : Line)
  | corner (w : ℕ) (x y : Line) (c : ℤ)
  | pad (w : ℕ) (x : Line)

def HLine.list : HLine → List Outer
  | .single w x =>
    [⟨6000*w,e14 10,poly x x⟩,⟨-276*w,e14 0,poly x x⟩,
      ⟨-552*w,e14 1,poly x x⟩,⟨-322*w,e14 4,poly x x⟩]
  | .corner w x y c =>
    [⟨6000*w,e14 10,poly x x⟩,⟨-276*w,e14 0,poly x x⟩,⟨552*w,e14 1,poly x y⟩,
      ⟨276*w,e14 1,poly y y⟩,⟨-552*w,e14 6,poly y y⟩,
      ⟨12000*w*c,e14 13,poly x slope⟩,
      ⟨6000*w*c*c,e14 13,e14 1⟩,⟨-12000*w*c*c,e14 13,e14 6⟩,
      ⟨6000*w*c*c,e14 13,e14 4⟩]
  | .pad w x => [⟨6000*w,e14 1,poly x x⟩]

theorem dot_slope (z : Pole) : slope.dot z=z.d := by simp [Line.dot,slope]

theorem HLine.satisfied {z : Pole} (h : z.Heavy) (x : HLine) :
    0 ≤ price 14 z.lift x.list := by
  cases x with
  | single w x =>
    have hh := mul_nonneg (Nat.cast_nonneg (α:=ℝ) w) (mul_nonneg h.gap (sq_nonneg (x.dot z)))
    apply le_trans hh
    apply le_of_eq
    simp (disch := decide) only [list,price,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      Outer.evalAt,e14,eval_unit,Pole.lift,poly_eval]
    push_cast
    ring
  | corner w x y c =>
    have hh := mul_nonneg (Nat.cast_nonneg (α:=ℝ) w) (h.mark (x.dot z) (y.dot z) c)
    apply le_trans hh
    apply le_of_eq
    simp (disch := decide) only [list,price,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      Outer.evalAt,e14,eval_unit,Pole.lift,poly_eval,dot_slope,Pole.H]
    push_cast
    ring
  | pad w x =>
    have hh := mul_nonneg (Nat.cast_nonneg (α:=ℝ) w) (mul_nonneg h.side (sq_nonneg (x.dot z)))
    simp (disch := decide) only [list,price,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      Outer.evalAt,e14,eval_unit,Pole.lift,poly_eval]
    push_cast
    linarith only [hh]

end L128.Bound23.Price.Fork
#print axioms L128.Bound23.Price.Fork.HLine.satisfied
