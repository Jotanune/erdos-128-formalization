import Verify.Block
import Verify.Host
import Verify.Pushforward

/- Exact factors for the block matrices used in four-root field pricing.
   A successful check determines *all four* blocks, including the skew part.
   The columns of the factor are stored as indexed signed bit strings. -/
namespace L128.Bound23
open Erdos128 Host PSD Flags

structure Packed where
  width : ℕ
  word : ℕ

def Packed.read (v : Packed) (i : ℕ) : ℕ := (v.word >>> (v.width*i)) % (2^v.width)
def Packed.signed (v : Packed) (i : ℕ) : ℤ :=
  if v.read i % 2 == 0 then Int.ofNat (v.read i/2) else Int.negSucc (v.read i/2)

structure Form where
  dim : ℕ
  q : Packed
  X : Packed
  Z : Packed
  V : Packed

def Form.get (f : Form) (b : Packed) (i j : ℕ) := b.signed (i*f.dim+j)
def Form.neg (f : Form) (i j : ℕ) := -f.q.signed i*f.q.signed j

structure Squares where
  scale : ℕ
  rank : ℕ
  d : Packed
  L : Packed

def Squares.li (u : Squares) (i k : ℕ) := u.L.signed (i*u.rank+k)
def Squares.dot (u : Squares) (i j : ℕ) : ℕ → ℤ
  | 0 => 0
  | k+1 => u.dot i j k + (u.d.read k:ℤ)*u.li i k*u.li j k

def Squares.match4 (u : Squares) (f : Form) (i j : ℕ) : Bool :=
  let n := f.dim
  (u.dot i j u.rank == f.get f.X i j*u.scale) &&
  (u.dot i (n+j) u.rank == (f.neg i j+f.get f.Z i j)*u.scale) &&
  (u.dot (n+i) j u.rank == (f.neg i j-f.get f.Z i j)*u.scale) &&
  (u.dot (n+i) (n+j) u.rank == f.get f.V i j*u.scale)

def Squares.test (u : Squares) (f : Form) : Bool :=
  decide (0 < u.scale) && each f.dim fun i => each f.dim fun j => u.match4 f i j

noncomputable section
set_option maxHeartbeats 900000
def Form.vector (f : Form) (i : Fin f.dim) : ℝ := f.q.signed i
def Form.mat (f : Form) (v : Packed) (i j : Fin f.dim) : ℝ := f.get v i j
def Form.matrix (f : Form) := PSD.block (f.mat f.X) (f.mat f.Z) (f.mat f.V) f.vector
def Form.pos (f : Form) : Prop := Semidefinite f.matrix
def Form.index (f : Form) : Fin f.dim ⊕ Fin f.dim → ℕ
  | .inl i => i
  | .inr i => f.dim+i.val

variable {u : Squares} {f : Form}

theorem Squares.asSum (u : Squares) (i j n : ℕ) :
    (u.dot i j n:ℝ) = ∑ k : Fin n, (u.d.read k:ℝ)*(u.li i k:ℝ)*u.li j k := by
  rw [Fin.sum_univ_eq_sum_range (fun k => (u.d.read k:ℝ)*(u.li i k:ℝ)*u.li j k)]
  induction n with
  | zero => simp [dot]
  | succ n ih =>
    rw [dot,Int.cast_add,ih,Finset.sum_range_succ]
    push_cast
    rfl

theorem Squares.identity (h : u.test f = true) (i j : Fin f.dim ⊕ Fin f.dim) :
    (u.dot (f.index i) (f.index j) u.rank:ℝ) = f.matrix i j * u.scale := by
  simp only [test,Bool.and_eq_true,each_iff,match4,beq_iff_eq] at h
  rcases i with i|i <;> rcases j with j|j
  · have H := (h.2 i i.isLt j j.isLt).1.1.1
    simp only [Form.index,Form.matrix,PSD.block,Form.mat,H]
    push_cast
    rfl
  · have H := (h.2 i i.isLt j j.isLt).1.1.2
    simp only [Form.index,Form.matrix,PSD.block,Form.mat,Form.vector,H,Form.neg]
    push_cast
    rfl
  · have H := (h.2 i i.isLt j j.isLt).1.2
    simp only [Form.index,Form.matrix,PSD.block,Form.mat,Form.vector,H,Form.neg]
    push_cast
    rfl
  · have H := (h.2 i i.isLt j j.isLt).2
    simp only [Form.index,Form.matrix,PSD.block,Form.mat,H]
    push_cast
    rfl

theorem Squares.sound (h : u.test f = true) : f.pos := by
  have hp : (0:ℝ) < u.scale := by
    have hh := h
    rw [test,Bool.and_eq_true,decide_eq_true_eq] at hh
    exact_mod_cast hh.1
  let p := fun k : Fin u.rank => (u.d.read k : ℝ)/u.scale
  let l := fun (k : Fin u.rank) (i : Fin f.dim ⊕ Fin f.dim) => (u.li (f.index i) k:ℝ)
  have he : f.matrix = fun i j => lawMean p fun k => l k i * l k j := by
    funext i j
    apply mul_right_cancel₀ hp.ne'
    rw [← identity h,asSum,lawMean,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k _
    unfold p l
    field_simp
    ring
  unfold Form.pos
  rw [he]
  exact PSD.gram p l (fun k => div_nonneg (Nat.cast_nonneg _) hp.le)

theorem Form.absolute (h : f.pos) (p : Fin f.dim → ℝ) (d : ℝ) :
    mult f.vector p * |d| ≤ (quad (f.mat f.X) p + d^2 * quad (f.mat f.V) p)/2 := by
  have hh := PSD.block_bound (X:=f.mat f.X) (Z:=f.mat f.Z) (V:=f.mat f.V)
    (q:=f.vector) h p 1 d
  linarith only [hh]

end
end L128.Bound23
#print axioms L128.Bound23.Squares.identity
#print axioms L128.Bound23.Squares.sound
#print axioms L128.Bound23.Form.absolute
