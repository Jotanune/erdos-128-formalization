import Paths.Digits

namespace L128.Paths.Digits
set_option warningAsError true
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192


structure Tag where
  length : ℕ
  z : ℤ
  d : ℕ

namespace Tag
variable {B : ℕ} {x p q : ℝ} {a b : Tag}

def At (B : ℕ) (x : ℝ) (a : Tag) (p : ℝ) : Prop :=
  0<a.d ∧ Rep B x a.length a.z (a.d*p)

def check (a : Tag) (B : ℕ) : Bool := decide (a.length < B) && (a.z==0)
def const (j : ℤ) : Tag := ⟨j.natAbs,j,1⟩
def var (B : ℕ) : Tag := ⟨1,B,1⟩
def add (a b : Tag) : Tag :=
  ⟨b.d*a.length+a.d*b.length,b.d*a.z+a.d*b.z,a.d*b.d⟩
def mul (a b : Tag) : Tag :=
  ⟨a.length*b.length,a.z*b.z,a.d*b.d⟩
def quot (a : Tag) (n : ℕ) : Tag := ⟨a.length,a.z,a.d*(n+1)⟩

theorem At.zero (h : At B x a p) (e : check a B=true) : p=0 := by
  have he := Bool.and_eq_true_iff.mp e
  have hp := h.2.detect (of_decide_eq_true he.1) (eq_of_beq he.2)
  exact (mul_eq_zero.mp hp).resolve_left (Nat.cast_ne_zero.mpr h.1.ne')

theorem At.const (j : ℤ) : At B x (Tag.const j) j := by
  refine ⟨Nat.zero_lt_one,?_⟩
  simpa only [Tag.const,Nat.cast_one,one_mul] using Rep.const (B:=B) (x:=x) j

theorem At.var : At B x (Tag.var B) x := by
  refine ⟨Nat.zero_lt_one,?_⟩
  simpa only [Tag.var,Nat.cast_one,one_mul] using Rep.var B x

theorem At.add (h : At B x a p) (k : At B x b q) :
    At B x (Tag.add a b) (p+q) := by
  refine ⟨Nat.mul_pos h.1 k.1,?_⟩
  have h₁ := (h.2.mulInt b.d).add (k.2.mulInt a.d)
  simp only [Int.natAbs_natCast,Int.cast_natCast] at h₁
  dsimp only [Tag.add]
  convert h₁ using 1
  push_cast
  ring

theorem At.mul (h : At B x a p) (k : At B x b q) :
    At B x (Tag.mul a b) (p*q) := by
  refine ⟨Nat.mul_pos h.1 k.1,?_⟩
  dsimp only [Tag.mul]
  convert h.2.mul k.2 using 1
  push_cast
  ring

theorem At.quot (h : At B x a p) (n : ℕ) :
    At B x (Tag.quot a n) (p/((n:ℝ)+1)) := by
  refine ⟨Nat.mul_pos h.1 (Nat.succ_pos n),?_⟩
  dsimp only [Tag.quot]
  push_cast
  rw [mul_assoc,mul_div_cancel₀ _ (by positivity)]
  exact h.2
end Tag

inductive Expr
 | coeff (z : ℤ)
 | X
 | plus (p q : Expr)
 | times (p q : Expr)
 | div (p : Expr) (n : ℕ)

namespace Expr
instance (n : ℕ) : OfNat Expr n where ofNat:=.coeff n
instance : Add Expr where add := .plus
instance : Mul Expr where mul := .times
instance : Neg Expr where neg a := times (coeff (-1)) a
instance : Sub Expr where sub a b := plus a (-b)
instance : HDiv Expr ℕ Expr where hDiv a d := div a (d-1)
def power (a : Expr) : ℕ → Expr
  | 0 => 1
  | n+1 => times (power a n) a
instance : Pow Expr ℕ where pow:=power

def tag (B : ℕ) : Expr → Tag
  | .coeff z => Tag.const z
  | .X => Tag.var B
  | .plus p q => Tag.add (tag B p) (tag B q)
  | .times p q => Tag.mul (tag B p) (tag B q)
  | .div p n => Tag.quot (tag B p) n

noncomputable def val (x : ℝ) : Expr → ℝ
  | .coeff z => z
  | .X => x
  | .plus p q => val x p + val x q
  | .times p q => val x p * val x q
  | .div p n => val x p / ((n:ℝ)+1)

theorem at_val (B : ℕ) (x : ℝ) (p : Expr) : Tag.At B x (tag B p) (val x p) := by
  induction p with
  | coeff z => exact Tag.At.const z
  | X => exact Tag.At.var
  | plus _ _ h g => exact h.add g
  | times _ _ h g => exact h.mul g
  | div _ n h => exact h.quot n

variable {x : ℝ} {p q : Expr}
@[simp] theorem eval_const (x : ℝ) (z : ℤ) : val x (.coeff z) = z := rfl
@[simp] theorem eval_nat (x : ℝ) (n : ℕ) : val x (OfNat.ofNat n : Expr) = (n:ℝ) := by
  change ((n:ℤ):ℝ)=_
  rw [Int.cast_natCast]
@[simp] theorem eval_X (x : ℝ) : val x X = x := rfl
@[simp] theorem eval_plus (p q : Expr) : val x (p+q) = val x p+val x q := rfl
@[simp] theorem eval_mul (p q : Expr) : val x (p*q) = val x p*val x q := rfl
@[simp] theorem eval_neg (p : Expr) : val x (-p) = -val x p := by
  change ((-1:ℤ):ℝ)*val x p = _
  rw [Int.cast_neg,Int.cast_one,neg_one_mul]
@[simp] theorem eval_sub (p q : Expr) : val x (p-q) = val x p - val x q := by
  change val x (p+ -q) = _
  rw [eval_plus,eval_neg,sub_eq_add_neg]
@[simp] theorem eval_div (p : Expr) (n : ℕ) [NeZero n] : val x (p/n) = val x p / (n:ℝ) := by
  change val x p / (((n-1:ℕ):ℝ)+1) = _
  rw [←Nat.cast_one (R:=ℝ),←Nat.cast_add,Nat.sub_add_cancel (Nat.pos_of_ne_zero (NeZero.ne n))]
@[simp] theorem eval_pow (p : Expr) (n : ℕ) : val x (p^n)=val x p ^ n := by
  induction n with
  | zero =>
    change val x 1 = _
    rw [eval_nat,pow_zero,Nat.cast_one]
  | succ n ih =>
    change val x (p^n*p) = _
    rw [eval_mul,ih,pow_succ]

def check (B : ℕ) (p : Expr) : Bool := Tag.check (tag B p) B

theorem reflect {B : ℕ} (h : check B p=true) (x : ℝ) : val x p=0 :=
  (p.at_val B x).zero h
theorem agree {B : ℕ} (h : check B (p-q)=true) (x : ℝ) : val x p=val x q :=
  sub_eq_zero.mp (by rw [←eval_sub]; exact reflect h x)
end Expr

end L128.Paths.Digits
#print axioms L128.Paths.Digits.Expr.reflect
#print axioms L128.Paths.Digits.Expr.agree
