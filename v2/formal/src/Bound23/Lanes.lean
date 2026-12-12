import Verify.Host
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/- The digit tests below use integer arithmetic throughout. A word can
   encode all hosts and Bernstein ordinates of a single functional. -/
namespace L128.Bound23.Lanes

set_option exponentiation.threshold 512
def bits : ℕ := 416
def base : ℕ := 2^bits
def digit (x i : ℕ) := (x / base^i) % base
def ones (n : ℕ) := (base^n - 1)/(base-1)
def mask (n c : ℕ) := ones n * (c-1)
def limit (n c x : ℕ) : Prop := ∀ i < n, digit x i < c
def cut (n c x : ℕ) := x &&& mask n c

theorem base_pos : 0 < base := by decide +kernel
theorem base_gt : 1 < base := by decide +kernel

variable {x y i n c k b : ℕ}

theorem first (x : ℕ) : digit x 0 = x % base := by simp [digit]

theorem next (x i : ℕ) : digit x (i+1) = digit (x/base) i := by
  rw [digit,digit,Nat.div_div_eq_div_mul,pow_succ',Nat.mul_comm base (base^i)]

theorem add_step (h : x%base + y%base < base) :
    (x+y)/base = x/base + y/base := by
  have E : x+y = (x%base+y%base)+base*(x/base+y/base) := by
    rw [mul_add]
    linarith only [Nat.mod_add_div x base,Nat.mod_add_div y base]
  rw [E,Nat.add_mul_div_left _ _ base_pos,Nat.div_eq_of_lt h,zero_add]

theorem mul_step (h : x%base*k < base) :
    (x*k)/base = x/base*k := by
  have E : x*k = x%base*k+base*(x/base*k) := by
    rw [← mul_assoc,← add_mul,Nat.mod_add_div]
  rw [E,Nat.add_mul_div_left _ _ base_pos,Nat.div_eq_of_lt h,zero_add]

theorem digit_add (hi : i < n) (h : ∀ j < n, digit x j+digit y j < base) :
    digit (x+y) i = digit x i + digit y i := by
  induction i generalizing x y n with
  | zero =>
    have h0 := h 0 hi
    rw [first,first] at h0
    rw [first,first,first,Nat.add_mod,Nat.mod_eq_of_lt h0]
  | succ i ih =>
    have h0 := h 0 (by omega)
    rw [first,first] at h0
    rw [next,next x,next y,add_step h0]
    exact ih (n:=n-1) (by omega) (fun j hj => by
      rw [← next,← next]
      exact h (j+1) (by omega))

theorem digit_mul (hi : i < n) (h : ∀ j < n, digit x j*k < base) :
    digit (x*k) i = digit x i*k := by
  induction i generalizing x n with
  | zero =>
    have h0 := h 0 hi
    rw [first] at h0
    rw [first,first,← Nat.mod_mul_mod,Nat.mod_eq_of_lt h0]
  | succ i ih =>
    have h0 := h 0 (by omega)
    rw [first] at h0
    rw [next,next x,mul_step h0]
    exact ih (n:=n-1) (by omega) (fun j hj => by
      rw [← next]
      exact h (j+1) (by omega))

theorem rep (n : ℕ) : ones n * (base-1)+1 = base^n := by
  have h : ∃ t : ℕ, t*(base-1)+1 = base^n := by
    induction n with
    | zero => exact ⟨0,by simp⟩
    | succ k ih =>
      obtain ⟨t,h⟩ := ih
      refine ⟨1+base*t,?_⟩
      rw [pow_succ',← h]
      have hp := base_pos
      rw [add_mul,one_mul,mul_assoc,add_comm (base-1),add_assoc,Nat.sub_add_cancel hp]
      ring
  obtain ⟨t,h⟩ := h
  rw [ones,← h,Nat.add_sub_cancel,Nat.mul_div_cancel _ (Nat.sub_pos_of_lt base_gt)]

theorem ones_succ (n : ℕ) : ones (n+1) = 1+base*ones n := by
  apply Nat.eq_of_mul_eq_mul_right (Nat.sub_pos_of_lt base_gt)
  have he := rep (n+1)
  rw [pow_succ',← rep n] at he
  rw [add_mul,one_mul,mul_assoc]
  have h := base_pos
  rw [mul_add,mul_one] at he
  omega

theorem digit_ones (hi : i < n) : digit (ones n) i = 1 := by
  induction i generalizing n with
  | zero =>
    cases n with
    | zero => omega
    | succ n =>
      rw [first,ones_succ,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt base_gt]
  | succ i ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [next,ones_succ,Nat.add_mul_div_left _ _ base_pos,Nat.div_eq_of_lt base_gt,zero_add]
      exact ih (by omega)

theorem broadcast (hi : i < n) (hc : c < base) : digit (ones n * c) i = c := by
  rw [digit_mul hi (by intro j hj; rw [digit_ones hj,one_mul]; exact hc),digit_ones hi,one_mul]

theorem digit_and (x y i : ℕ) : digit (x &&& y) i ≤ digit y i := by
  have he (z : ℕ) : digit z i = (z >>> (bits*i)) &&& (2^bits - 1) := by
    rw [digit,base,Nat.and_two_pow_sub_one_eq_mod,Nat.shiftRight_eq_div_pow,pow_mul]
  rw [he,he,Nat.shiftRight_and_distrib,Nat.and_assoc]
  exact Nat.and_le_right

theorem cut_bound (h : 0 < c) (hu : c ≤ base) : limit n c (cut n c x) := by
  intro i hi
  refine lt_of_le_of_lt (digit_and _ _ _) ?_
  rw [mask,broadcast hi (by omega)]
  omega

theorem limit.add (hx : limit n c x) (hy : limit n b y) (hu : c+b ≤ base) (hi : i < n) :
    digit (x+y) i = digit x i + digit y i :=
  digit_add hi fun j hj => lt_of_lt_of_le (Nat.add_lt_add (hx j hj) (hy j hj)) hu

theorem limit.scale (hx : limit n c x) (hu : c*k < base) (hi : i < n) :
    digit (x*k) i = digit x i * k :=
  digit_mul hi fun j hj => lt_of_le_of_lt (Nat.mul_le_mul_right k (hx j hj).le) hu

end L128.Bound23.Lanes
#print axioms L128.Bound23.Lanes.digit_add
#print axioms L128.Bound23.Lanes.digit_mul
#print axioms L128.Bound23.Lanes.cut_bound
