import Paths.Expression

namespace L128.Paths.Digits
set_option warningAsError true
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192


namespace Expr
/- a,b are the two nonnegative distances from the endpoints,
multiplied by a common denominator. Every stored integer is one
less than the coefficient it encodes. -/
def term (n : ℕ) : Expr := coeff ((n:ℤ)+1)
def bern (a b : Expr) (k : ℕ) : List ℕ → Expr
 | [] => term k
 | j::rest => term k * b^(rest.length+1) + a * bern a b j rest

theorem term_pos (k : ℕ) (x : ℝ) : 0 < val x (term k) := by
  simp only [term,eval_const,Int.cast_add,Int.cast_natCast,Int.cast_one]
  positivity

theorem bern_pos (a b : Expr) (x : ℝ) (ha : 0 ≤ val x a) (hb : 0 ≤ val x b)
    (hs : 0 < val x a+val x b) (k : ℕ) (rest : List ℕ) :
    0 < val x (bern a b k rest) := by
  induction rest generalizing k with
  | nil => exact term_pos k x
  | cons j rest ih =>
    rw [bern,eval_plus,eval_mul,eval_mul,eval_pow]
    rcases ha.eq_or_lt with h|h
    · rw [←h,zero_mul,add_zero]
      rw [←h,zero_add] at hs
      exact mul_pos (term_pos _ _) (pow_pos hs _)
    · exact add_pos_of_nonneg_of_pos
        (mul_nonneg (term_pos _ _).le (pow_nonneg hb _)) (mul_pos h (ih j))

structure Witness where
  scale : ℕ
  initial : ℕ
  rest : List ℕ
  bits : ℕ

def test (p a b : Expr) (w : Witness) : Bool :=
  check (2^w.bits) (term w.scale*p - bern a b w.initial w.rest)

theorem certified {p a b : Expr} {w : Witness} (hc : test p a b w=true)
    {x : ℝ} (ha : 0 ≤ val x a) (hb : 0 ≤ val x b) (hs : 0 < val x a+val x b) :
    0 < val x p := by
  have h := agree (B:=2^w.bits) (p:=term w.scale*p) (q:=bern a b w.initial w.rest) hc x
  rw [eval_mul] at h
  have hpos : 0 < val x (term w.scale)*val x p := h.symm ▸ bern_pos a b x ha hb hs _ _
  exact pos_of_mul_pos_right hpos (term_pos _ _).le

def dL (d l : ℕ) : Expr := coeff d*X - coeff l
def dH (d h : ℕ) : Expr := coeff h - coeff d*X

theorem interval {p : Expr} {d l h : ℕ} {w : Witness}
    (hc : test p (dL d l) (dH d h) w=true) (hne : l<h)
    {x : ℝ} (hl : (l:ℝ) ≤ d*x) (hu : d*x ≤ (h:ℝ)) : 0 < val x p := by
  apply certified hc
  · simpa only [dL,eval_mul,eval_sub,eval_const,eval_X,Int.cast_natCast] using sub_nonneg.mpr hl
  · simpa only [dH,eval_mul,eval_sub,eval_const,eval_X,Int.cast_natCast] using sub_nonneg.mpr hu
  · simp only [dL,dH,eval_mul,eval_sub,eval_const,eval_X,Int.cast_natCast]
    have hlt : (l:ℝ)<h := by exact_mod_cast hne
    linarith only [hlt]
end Expr

end L128.Paths.Digits
#print axioms L128.Paths.Digits.Expr.interval
