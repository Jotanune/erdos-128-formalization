import Fork.Pole

namespace L128.Bound23.Price.Fork
open Erdos128 Host
set_option maxHeartbeats 1500000

def unit (n i : ℕ) := pack n fun j => if i=j then 1 else 0
theorem eval_unit (n : ℕ) (f : Vec) {i : ℕ} (h : i<n) :
    eval n f (unit n i) = f i := by
  rw [unit,eval_pack]
  simp [mul_ite,Finset.mem_range,h]

structure Line where
  o : ℤ
  d : ℤ
  q : ℤ
  a : ℤ

def Line.product (x y : Line) : ℕ → ℤ
  | 0 => x.o*y.o
  | 1 => x.o*y.d+x.d*y.o
  | 2 => x.o*y.q+x.q*y.o
  | 3 => x.o*y.a+x.a*y.o
  | 4 => x.d*y.d
  | 5 => x.d*y.q+x.q*y.d
  | 6 => x.d*y.a+x.a*y.d
  | 7 => x.q*y.q
  | 8 => x.q*y.a+x.a*y.q
  | 9 => x.a*y.a
  | _ => 0

def poly (x y : Line) := pack 14 (x.product y)

noncomputable section

def Pole.lift (z : Pole) : Vec
  | 0 => 1
  | 1 => z.d
  | 2 => z.q
  | 3 => z.a
  | 4 => z.d*z.d
  | 5 => z.d*z.q
  | 6 => z.d*z.a
  | 7 => z.q*z.q
  | 8 => z.q*z.a
  | 9 => z.a*z.a
  | 10 => z.p
  | 11 => z.i
  | 12 => z.ρ
  | 13 => z.v
  | _ => 0

def Line.dot (x : Line) (z : Pole) := (x.o:ℝ)+x.d*z.d+x.q*z.q+x.a*z.a

theorem poly_eval (z : Pole) (x y : Line) :
    eval 14 z.lift (poly x y)=x.dot z*y.dot z := by
  rw [poly,eval_pack]
  simp only [Finset.sum_range_succ,Finset.range_zero,Finset.sum_empty,Pole.lift,
    Line.dot,Line.product,Int.cast_add,Int.cast_mul,Int.cast_zero]
  ring

end
end L128.Bound23.Price.Fork
#print axioms L128.Bound23.Price.Fork.poly_eval
