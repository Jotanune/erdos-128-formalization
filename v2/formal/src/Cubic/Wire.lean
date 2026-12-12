import Cubic.Physical
import Operator.Projection

/- Compute in integers on compressed signatures. All arrays are total,
   with zero extension. Only decoded values used by the theorem matter. -/
namespace L128.Bound23.Cubic
open Erdos128 Host Flags Universal PSD Price Operator
set_option maxHeartbeats 1600000

abbrev Tape := Array ℤ
def tape (len : ℕ) (p : Packed) : Tape := (Array.range len).map p.signed
def look (xs : Tape) (i : ℕ) : ℤ := xs[i]?.getD 0
def inner : ℕ → (ℕ → ℤ) → (ℕ → ℤ) → ℤ
  | 0, _, _ => 0
  | n+1, x, y => inner n x y + x n * y n

structure Panel where
  s : ℤ
  zero : ℤ
  one : ℤ
  u : Tape
  err : Tape

structure Rule where
  f : Base
  root : ℕ
  ch : ℤ
  cl : ℤ
  cut : ℤ
  x : Tape
  p : Tape
  m : Tape
  q : Tape
  v : Tape
  tax : Tape
  N : Tape
  D : Tape
  lo : Panel
  hi : Panel

def Rule.n (a : Rule) := a.f.dim
def Rule.H (a : Rule) : ℤ := a.f.g
def Rule.mark (a : Rule) := a.root != 0
def row (x : Tape) (n i j : ℕ) := look x (i*n+j)
def tri (x : Tape) (n i j k : ℕ) := row x n (i*n+j) k
def Panel.fixing (s : Panel) (e : Bool) : ℤ := if e then s.one else s.zero

def Rule.y (a : Rule) (z : Panel) (i j k : ℕ) :=
  ((z.s-4*a.cut)*a.H+a.cl*look a.x i)*look a.q j*look a.q k
def Rule.t (a : Rule) (i j k : ℕ) :=
  if a.mark then 2*a.cut*(2*a.H*look a.q j*look a.v k-look a.m i*look a.v j*look a.v k)
  else (4*a.cut*a.H + a.ch*look a.x i)*look a.q j*look a.q k

def Rule.error (a : Rule) (z : Panel) (i j k : ℕ) :=
  a.y z i j k-a.t i j k-a.H^2*inner a.n (row a.N a.n i) (tri z.u a.n j k)
def six (f : ℕ → ℕ → ℕ → ℤ) (i j k : ℕ) :=
  f i j k + f i k j + f j i k + f j k i + f k i j + f k j i
def Rule.intValue (a : Rule) (z : Panel) (i j k l : ℕ) (e : Bool) : ℤ :=
  let n := a.n
  let H := a.H
  let pp := if e then look a.p i*look a.p j else 0
  4*H*(pp-2*a.cut*H)*look a.q k*look a.q l -
    2*look a.x i*(a.y z j k l + a.t j k l) +
    H*look a.x i*look a.x j*inner n (row a.N n k) (row a.N n l) +
    H^3*inner n (tri z.u n i j) (tri z.u n k l) +
    2*look a.tax i*tri z.err n j k l +
    H^2*z.fixing e*inner n (row a.D n k) (row a.D n l)

noncomputable section

def Rule.den (a : Rule) : ℝ := a.H
def Rule.pts (a : Rule) : Data ℕ :=
  ⟨a.n,a.mark,a.cl/a.den,a.ch/a.den,
    fun i => look a.x i/a.den,fun i => look a.p i/a.den,
    fun i => look a.q i/a.den,fun i => look a.v i/a.den,
    fun i => look a.m i/a.den,fun i => look a.tax i/a.den,
    fun i j => row a.N a.n i j/a.den,fun i j => row a.D a.n i j/a.den⟩
def Rule.side (a : Rule) (z : Panel) : Side ℕ :=
  ⟨z.s/a.den,fun i j k => tri z.u a.n i j k/a.den,fun i j k => tri z.err a.n i j k/a.den^4⟩

theorem inner_real (x y : ℕ → ℤ) (n : ℕ) {H : ℝ} (hh : 0 < H) :
    (inner n x y : ℝ) = H^2 * dot n (fun i => x i/H) (fun i => y i/H) := by
  unfold dot
  induction n with
  | zero => simp [inner]
  | succ n ih =>
    rw [inner,Int.cast_add,Int.cast_mul,ih,Finset.sum_range_succ,mul_add]
    congr 1
    field_simp
    ring

variable {a : Rule} (hh : 0 < a.den) (hb : (a.cut:ℝ) = b*a.den)
include hh hb

theorem y_real (z : Panel) (i j k : ℕ) :
    (a.y z i j k:ℝ) = a.den^4 * a.pts.light (a.side z).s i j k := by
  simp only [Rule.y,Int.cast_mul,Int.cast_add,Int.cast_sub,Int.cast_ofNat,hb,show (a.H:ℝ) = a.den from rfl,
    Data.light,Rule.pts,Rule.side]
  field_simp
  ring

theorem t_real (i j k : ℕ) :
    (a.t i j k:ℝ) = a.den^4 * a.pts.heavy i j k := by
  unfold Rule.t Data.heavy
  dsimp only [Rule.pts]
  split <;> simp only [Int.cast_mul,Int.cast_add,Int.cast_sub,Int.cast_ofNat,hb,show (a.H:ℝ) = a.den from rfl]
    <;> field_simp <;> ring

theorem error_real (z : Panel) (i j k : ℕ) :
    (a.error z i j k:ℝ) = a.den^4 * a.pts.residual (a.side z) i j k := by
  rw [Rule.error,Int.cast_sub,Int.cast_sub,Int.cast_mul,Int.cast_pow,← Rule.den,
    y_real hh hb,t_real hh hb,inner_real _ _ _ hh]
  unfold Data.residual
  rw [mul_sub,mul_sub]
  congr 1
  change _ = a.den^4 * dot a.n _ _
  rw [← mul_assoc,← pow_add]
  rfl

theorem six_real (z : Panel) (i j k : ℕ)
    (bound : |six (a.error z) i j k| ≤ 6*tri z.err a.n i j k) :
    |sy (a.pts.residual (a.side z)) i j k| ≤ 6*(a.side z).B i j k := by
  have H : |(six (a.error z) i j k:ℝ)| ≤ 6*(tri z.err a.n i j k:ℝ) := by exact_mod_cast bound
  simp only [six,Int.cast_add,error_real hh hb,← mul_add,abs_mul,abs_of_pos (pow_pos hh 4)] at H
  dsimp only [Rule.side]
  rw [← mul_div_assoc,le_div_iff₀ (pow_pos hh 4),mul_comm]
  exact H

def Rule.literal (a : Rule) (z : Panel) (i j k l : ℕ) (e : Bool) : ℝ :=
  a.pts.value (a.side z) i j k l (if e then a.pts.p i * a.pts.p j else 0)
    (z.fixing e/a.den)

theorem value_real (z : Panel) (i j k l : ℕ) (e : Bool) :
    (a.intValue z i j k l e:ℝ) = 4*a.den^5*a.literal z i j k l e := by
  have he : ((if e then look a.p i * look a.p j else 0 : ℤ):ℝ) =
      a.den^2 * (if e then a.pts.p i*a.pts.p j else 0) := by
    split_ifs
    · simp only [Int.cast_mul,Rule.pts]
      field_simp
      <;> ring
    · simp
  simp only [Rule.intValue,Int.cast_add,Int.cast_mul,Int.cast_sub,Int.cast_pow,
    Int.cast_ofNat,y_real hh hb,t_real hh hb,inner_real _ _ _ hh,hb,
    show (a.H:ℝ) = a.den from rfl,he,Rule.literal,Data.value]
  have tr (x : ℤ) : (x:ℝ) = a.den * ((x:ℝ)/a.den) := (mul_div_cancel₀ _ hh.ne').symm
  have ht : (tri z.err a.n j k l:ℝ) = a.den^4*(a.side z).B j k l :=
    (mul_div_cancel₀ _ (pow_pos hh 4).ne').symm
  conv_lhs =>
    rw [tr (look a.x i),tr (look a.x j),tr (look a.q k),tr (look a.q l),
      tr (look a.tax i),ht,tr (z.fixing e)]
  dsimp only [Rule.pts,Rule.side]
  ring

end
end L128.Bound23.Cubic
#print axioms L128.Bound23.Cubic.six_real
#print axioms L128.Bound23.Cubic.value_real
