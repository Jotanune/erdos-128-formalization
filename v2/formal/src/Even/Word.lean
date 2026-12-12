import Verify.Host
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Fourteen signed integer coordinates. The minimum used lane width
is 128 bits. The stated bounds forbid carries across every packed sum. -/
namespace L128.Bound23.Even
open Host

def radix : Nat := 2^128
def bias : Nat := 2^96
def zeroWord : Nat := (List.range 14).foldl (fun x _ => x*radix+bias) 0
def lane (x j : Nat) : Nat := (x >>> (128*j)) % radix
def small (m x : Nat) : Prop := ∀ j < 14, lane x j ≤ m*bias
def decoded (x j m : Nat) : ℤ := (lane x j:ℤ) - m*(bias:ℤ)

theorem lane_div (x j : Nat) : lane x j = (x / radix^j) % radix := by
  rw [lane,Nat.shiftRight_eq_div_pow,radix,pow_mul]

theorem lane_zero (x : Nat) : lane x 0 = x % radix := by rw [lane_div,pow_zero,Nat.div_one]

theorem lane_succ (x j : Nat) : lane x (j+1) = lane (x/radix) j := by
  rw [lane_div,lane_div,Nat.div_div_eq_div_mul,pow_succ']

theorem zeroWord_lane {j : Nat} (hj : j < 14) : lane zeroWord j = bias := by
  have H : each 14 (fun i => lane zeroWord i == bias) = true := by decide +kernel
  exact beq_iff_eq.mp (each_iff.mp H _ hj)

theorem zeroWord_small : small 2 zeroWord := by
  intro j hj
  rw [zeroWord_lane hj]
  omega

theorem lane_add_aux (x y j : Nat) (h : ∀ i ≤ j, lane x i + lane y i < radix) :
    lane (x+y) j = lane x j + lane y j := by
  have h0 := h 0 (Nat.zero_le _)
  rw [lane_zero,lane_zero] at h0
  induction j generalizing x y with
  | zero => rw [lane_zero,lane_zero,lane_zero,Nat.add_mod,Nat.mod_eq_of_lt h0]
  | succ j ih =>
    have H : (x+y)/radix = x/radix + y/radix := by
      have E : x+y = (x%radix+y%radix)+radix*(x/radix+y/radix) := by
        rw [mul_add]
        linarith only [Nat.mod_add_div x radix,Nat.mod_add_div y radix]
      rw [E,Nat.add_mul_div_left _ _ (by decide : 0 < radix),Nat.div_eq_of_lt h0,zero_add]
    rw [lane_succ,lane_succ x,lane_succ y,H]
    apply ih
    · intro i hi
      rw [← lane_succ,← lane_succ]
      exact h (i+1) (by omega)
    · rw [← lane_zero,← lane_zero,← lane_succ,← lane_succ]
      exact h 1 (by omega)

theorem add_small {u v x y : Nat} (hx : small u x) (hy : small v y) (hu : u+v ≤ 400000) :
    small (u+v) (x+y) ∧ ∀ j < 14, lane (x+y) j = lane x j + lane y j := by
  have h (j : Nat) (hj : j < 14) : lane x j + lane y j ≤ (u+v)*bias := by
    rw [add_mul]
    exact Nat.add_le_add (hx _ hj) (hy _ hj)
  have he (j : Nat) (hj : j < 14) : lane (x+y) j = lane x j + lane y j := by
    apply lane_add_aux
    intro i hi
    exact lt_of_le_of_lt (le_trans (h i (by omega)) (Nat.mul_le_mul_right _ hu))
      (by decide +kernel : 400000*bias < radix)
  exact ⟨fun j hj => by rw [he j hj]; exact h j hj,he⟩

theorem add_decoded {u v x y p q j : Nat} (hx : small u x) (hy : small v y)
    (hu : u+v ≤ 400000) (hj : j < 14) :
    decoded (x+y) j (p+q) = decoded x j p + decoded y j q := by
  rw [decoded,decoded,decoded,(add_small hx hy hu).2 _ hj]
  push_cast
  ring

end L128.Bound23.Even
#print axioms L128.Bound23.Even.add_decoded
