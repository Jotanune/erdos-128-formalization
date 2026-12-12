import Operator.Payment

namespace L128.Bound23.Operator
open Universal Erdos128 Host Flags PSD Price
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192

structure Layer where
  amount : Packed
  dev : Packed
  plus : Packed
  minus : Packed
  fee : ℤ
  zero : ℤ
  edge : ℤ

def Layer.fits (t : Layer) (f : Base) (c : Part) (s h : ℚ) (k : ℕ) : Bool :=
  let v : ℚ := k
  decide ((t.fee:ℚ) = v^2*(2*target) ∧ (t.zero:ℚ) = v^2*h*(0-s) ∧ (t.edge:ℚ) = v^2*h*(1-s)) &&
  each (2^f.n) fun i =>
   decide ((t.amount.signed i:ℚ) = v*f.amount i ∧ (t.dev.signed i:ℚ) = v*f.dev i ∧
     (t.plus.signed i:ℚ) = v*(s-4*target+c.fee f i + f.light*f.dev i) ∧
     (t.minus.signed i:ℚ) = v*(s-4*target-c.fee f i + f.light*f.dev i))

structure Stencil where
  pair : Pair
  scale : ℕ
  left : Layer
  right : Layer

structure Decomp where
  stencil : Stencil
  lo : Squares
  hi : Squares

def Stencil.test (t : Stencil) : Bool :=
  let p := t.pair
  decide (0 < t.scale) && t.left.fits p.base p.lower p.lo (p.correction p.lo) t.scale &&
    t.right.fits p.base p.upper p.hi (p.correction p.hi) t.scale

def Decomp.test (d : Decomp) : Bool :=
  let p := d.stencil.pair
  p.test && d.lo.test (p.base.form p.lower) &&
    (if p.other.isSome then d.hi.test (p.base.form p.upper) else true)

def Stencil.Valid (s : Stencil) : Prop := s.pair.Valid ∧ s.test = true
theorem decompose {d : Decomp} (h : d.test = true) : d.stencil.pair.Valid := by
  simp only [Decomp.test,Bool.and_eq_true] at h
  have hh := Squares.sound h.1.2
  refine ⟨h.1.1,hh,?_⟩
  have he := h.2
  split_ifs at he with h₀
  · exact Squares.sound he
  · have H : d.stencil.pair.upper = d.stencil.pair.lower := by
      unfold Pair.upper
      cases h' : d.stencil.pair.other <;> simp [h'] at h₀ ⊢
    rw [H];exact hh

variable {f : Base} {p : Pair} {c : Part} {t : Layer} {k i : ℕ} {s h : ℚ}

theorem point (ht : t.fits f c s h k = true) (hi : i < 2^f.n) :
    (t.amount.signed i:ℝ) = k*(f.amount i:ℝ) ∧ (t.dev.signed i:ℝ) = k*(f.dev i:ℝ) ∧
    (t.plus.signed i:ℝ) = k*fee s f.light (f.dev i) (c.fee f i) ∧
    (t.minus.signed i:ℝ) = k*saving s f.light (f.dev i) (c.fee f i) := by
  simp only [Layer.fits,Bool.and_eq_true,decide_eq_true_eq,each_iff] at ht
  obtain ⟨ha,hb,hc,hd⟩ := ht.2 i hi
  have transport {x : ℤ} {y : ℚ} (e : (x:ℚ) = y) : (x:ℝ) = y := by exact_mod_cast e
  rw [transport ha,transport hb,transport hc,transport hd]
  simp only [fee,saving,target,Rat.cast_add,Rat.cast_sub,Rat.cast_mul,Rat.cast_div,
    Rat.cast_natCast,Rat.cast_ofNat,and_self]

theorem constants (ht : t.fits f c s h k = true) (e : Bool) :
    (t.fee:ℝ) = (k:ℝ)^2*(2*(23/1000)) ∧
    ((if e then t.edge else t.zero : ℤ):ℝ) = (k:ℝ)^2*(h:ℝ)*((if e then 1 else 0)-s) := by
  simp only [Layer.fits,Bool.and_eq_true,decide_eq_true_eq] at ht
  obtain ⟨ha,hb,hc⟩ := ht.1
  have transport {x : ℤ} {y : ℚ} (e : (x:ℚ) = y) : (x:ℝ) = y := by exact_mod_cast e
  cases e <;> simp only [Bool.false_eq_true,if_false,if_true,transport ha,transport hb,transport hc,
    target,Rat.cast_mul,Rat.cast_pow,Rat.cast_natCast,Rat.cast_ofNat,Rat.cast_div,Rat.cast_sub,
    Rat.cast_one,Rat.cast_zero,and_self]

structure Trio where
  a : ℤ
  x : ℤ
  v : ℤ

def left3 (t : Layer) (i j : ℕ) (e : Bool) : Trio :=
  let u := t.dev.signed i
  let v := t.dev.signed j
  let q := if e then t.amount.signed i * t.amount.signed j else 0
  ⟨4*(q-t.fee) - t.plus.signed i * v - u * t.plus.signed j,
   t.minus.signed i*t.minus.signed j + (if e then t.edge else t.zero), u*v⟩

def right3 (f : Base) (c : Part) (i j : ℕ) : Trio :=
  let u := f.form c
  let i := f.which i
  let j := f.which j
  ⟨f.q.signed i * f.q.signed j, u.get c.X i j, u.get c.V i j⟩

def product3 (l r : Trio) : ℤ := l.a*r.a + l.x*r.x + l.v*r.v

def price (t : Layer) (f : Base) (c : Part) (a : Tile) :=
  product3 (left3 t a.x a.y a.xy) (right3 f c a.z a.w)

theorem identity (ht : t.fits f c s h k = true) {a : Tile}
    (hi : a.x < 2^f.n) (hj : a.y < 2^f.n) :
    (price t f c a:ℝ) = 4*(k:ℝ)^2 * literal f c s h a := by
  obtain ⟨hp,hd,hu,hv⟩ := point ht hi
  obtain ⟨hp',hd',hu',hv'⟩ := point ht hj
  obtain ⟨hb,he⟩ := constants ht a.xy
  have hh : ((if a.xy then t.amount.signed a.x*t.amount.signed a.y else 0 : ℤ):ℝ) =
      (k:ℝ)^2 * (if a.xy then (f.amount a.x:ℝ)*(f.amount a.y:ℝ) else 0) := by
    split_ifs <;> simp only [Int.cast_mul,hp,hp',Int.cast_zero] <;> ring
  simp only [price,product3,left3,right3,literal,core,Base.form,Int.cast_add,Int.cast_sub,
    Int.cast_mul,Int.cast_ofNat,hh,hd,hu,hv,hd',hu',hv',hb,he]
  ring

end L128.Bound23.Operator
#print axioms L128.Bound23.Operator.decompose
#print axioms L128.Bound23.Operator.identity
