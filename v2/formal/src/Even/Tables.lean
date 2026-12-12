import Even.Word

/-! A flag map need not be canonical. It only has to depend on the
graph seen by its own positions. Arbitrary padding and collisions are
therefore safe. The table stores all fourteen dual assignments. -/
namespace L128.Bound23.Even
open Host

structure Kernel where
  dim : Nat
  key : Nat
  tags : Array Nat
  gram : Array Nat

abbrev Factor := Array Int

def Kernel.atFlag (a : Kernel) (x : Nat) : Nat := a.tags.getD x 0 % a.dim
def Kernel.read (a : Kernel) (i j : Nat) : Nat := a.gram.getD (i*a.dim+j) zeroWord
def Kernel.word (a : Kernel) (x y : Nat) : Nat := a.read (a.atFlag x) (a.atFlag y)
def kernelDot (f : Factor) (a b : Nat) : Nat → Int
  | 0 => 0
  | k+1 => kernelDot f a b k + f.getD (a+k) 0 * f.getD (b+k) 0
def Kernel.dot (a : Kernel) (f : Factor) (node i j : Nat) : Int :=
  kernelDot f ((node*a.dim+i)*a.dim) ((node*a.dim+j)*a.dim) a.dim
def Kernel.entry (a : Kernel) (f : Factor) (i j : Nat) : Bool :=
  let v := a.read i j
  each 14 fun p =>
    let x := lane v p
    decide (x ≤ 2*bias) && ((x:Int) == a.dot f p i j + bias)
def Kernel.rows (a : Kernel) (f : Factor) (start n : Nat) : Bool :=
  each n fun i => each a.dim fun j => a.entry f (start+i) j
def Kernel.success (a : Kernel) (f : Factor) : Bool :=
  decide (0 < a.dim) && a.rows f 0 a.dim

structure Kernel.Correct (a : Kernel) (f : Factor) : Prop where
  pos : 0 < a.dim
  test : ∀ i < a.dim, ∀ j < a.dim, a.entry f i j = true

def Kernel.Valid (a : Kernel) : Prop := ∃ f, a.Correct f

theorem Kernel.success_sound {a : Kernel} {f : Factor} (h : a.success f = true) :
    a.Valid := by
  simp only [success,Bool.and_eq_true,decide_eq_true_eq,rows,each_iff,zero_add] at h
  exact ⟨f,h.1,h.2⟩

theorem kernelDot_sum (f : Factor) (a b n : Nat) :
    (kernelDot f a b n:ℝ) = ∑ k ∈ Finset.range n,
      (f.getD (a+k) 0:ℝ) * (f.getD (b+k) 0:ℝ) := by
  induction n with
  | zero => simp [kernelDot]
  | succ n ih =>
    rw [kernelDot,Int.cast_add,Int.cast_mul,ih,Finset.sum_range_succ]

variable {a : Kernel} {f : Factor}

theorem Kernel.Correct.get (ha : a.Correct f) (x y : Nat) :
    small 2 (a.word x y) ∧ ∀ p < 14, decoded (a.word x y) p 1 =
      a.dot f p (a.atFlag x) (a.atFlag y) := by
  have E := ha.test (a.atFlag x) (Nat.mod_lt _ ha.pos) (a.atFlag y) (Nat.mod_lt _ ha.pos)
  simp only [entry,each_iff,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at E
  refine ⟨fun p hp => (E p hp).1,?_⟩
  intro p hp
  rw [word,decoded,(E p hp).2]
  simp

/-- All feature values come from the same factor table on both sides.
They are allowed to be signed integers. -/
theorem Kernel.Valid.positive {I : Type*} [Fintype I] (ha : a.Valid)
    (w : I → ℝ) (g : I → Nat) {p : Nat} (hp : p < 14) :
    0 ≤ ∑ i, w i * ∑ j, w j * (decoded (a.word (g i) (g j)) p 1:ℝ) := by
  obtain ⟨f,hf⟩ := ha
  let value (i : I) (k : Nat) : ℝ := f.getD ((p*a.dim+a.atFlag (g i))*a.dim+k) 0
  have H (i j : I) : (decoded (a.word (g i) (g j)) p 1:ℝ) =
      ∑ k ∈ Finset.range a.dim, value i k * value j k := by
    rw [(hf.get _ _).2 p hp,Kernel.dot,kernelDot_sum]
  have J : (∑ i, w i * ∑ j, w j * (decoded (a.word (g i) (g j)) p 1:ℝ)) =
      ∑ k ∈ Finset.range a.dim, (∑ i, w i * value i k)^2 := by
    simp only [H, pow_two,Finset.sum_mul,Finset.mul_sum]
    rw [Finset.sum_comm (s:=Finset.range a.dim)]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro j _
    ring
  exact J.symm ▸ (Finset.sum_nonneg fun k _ => sq_nonneg (∑ i, w i * value i k))

end L128.Bound23.Even
#print axioms L128.Bound23.Even.Kernel.Valid.positive
