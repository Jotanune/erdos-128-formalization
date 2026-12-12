import Erdos128.Definitions
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.EquivFin

/-! Certificates of coverage under one-vertex extensions.  A book packs
the adjacency matrix of each representative (8×8 including the diagonal)
and its eight colours.  Coverage is purely about the tested entries.
Neither uniqueness nor canonicity of the representatives is required. -/
namespace L128.Host

structure Book where
  size : Nat
  data : Nat

def Book.get (b : Book) (i : Nat) := (b.data >>> (72*i)) % 4722366482869645213696
def edge (g i j : Nat) : Bool := g.testBit (8*i+j)
def color (g i : Nat) : Bool := g.testBit (64+i)
def extendEdge (g m : Nat) : Nat → Nat → Bool
  | 0,0 => false
  | i+1,0 => m.testBit i
  | 0,j+1 => m.testBit j
  | i+1,j+1 => edge g i j

def extendColor (g : Nat) (c : Bool) : Nat → Bool
  | 0 => c
  | i+1 => color g i

def each : Nat → (Nat → Bool) → Bool
  | 0,_ => true
  | n+1,p => p n && each n p

def index (d : Nat) := d % 2048
def atPos (d i : Nat) := (d >>> (11+3*i)) % 8
def atInv (d i : Nat) := (d >>> (35+3*i)) % 8
def extract (w i : Nat) := (w >>> (60*i)) % 1152921504606846976

def permutation (k d : Nat) : Bool :=
  each k fun i => decide (atPos d i < k) && (atInv d (atPos d i) == i)

def matchesExtension (n g m : Nat) (c : Bool) (a d : Nat) : Bool :=
  each (n+1) fun i =>
    (color a i == extendColor g c (atPos d i)) &&
    each (n+1) fun j => edge a i j == extendEdge g m (atPos d i) (atPos d j)

def refuted (n g m d : Nat) : Bool :=
  decide (atPos d 0 < n) && decide (atPos d 1 < n) &&
  m.testBit (atPos d 0) && m.testBit (atPos d 1) && edge g (atPos d 0) (atPos d 1)

def entry (n g m : Nat) (c : Bool) (b : Book) (d : Nat) : Bool :=
  if index d == 2047 then refuted n g m d else
  decide (index d < b.size) && permutation (n+1) d &&
    matchesExtension n g m c (b.get (index d)) d

def checkRow (multi : Bool) (n g : Nat) (b : Book) (w : Nat) : Bool :=
  each (2^n) (fun m => entry n g m false b (extract w m)) &&
    (!multi || each (2^n) (fun m => entry n g m true b (extract w (2^n+m))))

def rows (multi : Bool) (n : Nat) (a b : Book) : Nat → List Nat → Bool
  | _,[] => true
  | i,w::ws => checkRow multi n (a.get i) b w && rows multi n a b (i+1) ws

def check (multi : Bool) (n : Nat) (a b : Book) (ws : List Nat) : Bool :=
  (ws.length == a.size) && rows multi n a b 0 ws

theorem each_iff {n : Nat} {p : Nat → Bool} : each n p = true ↔ ∀ i < n, p i = true := by
  induction n with
  | zero => simp [each]
  | succ n ih =>
    rw [each,Bool.and_eq_true,ih]
    constructor
    · rintro ⟨hl,hr⟩ i hi
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|h
      · exact hl
      · exact hr i h
    · exact fun h => ⟨h n (Nat.lt_succ_self _), fun i hi => h i (Nat.lt_succ_of_lt hi)⟩

theorem rows_get {m : Bool} {n i j : Nat} {a b : Book} {ws : List Nat}
    (h : rows m n a b i ws = true) (hl : i ≤ j) (hu : j < i+ws.length) :
    ∃ w, checkRow m n (a.get j) b w = true := by
  induction ws generalizing i with
  | nil => simp at hu; omega
  | cons w ws ih =>
    rw [rows,Bool.and_eq_true] at h
    rcases hl.eq_or_lt with he|he
    · exact ⟨w,he ▸ h.1⟩
    · simp only [List.length_cons] at hu
      exact ih h.2 he (by omega)

theorem check_get {multi c : Bool} {n j m : Nat} {a b : Book} {ws : List Nat}
    (hc : check multi n a b ws = true) (hj : j < a.size) (hm : m < 2^n)
    (ht : multi = false → c = false) :
    ∃ d, entry n (a.get j) m c b d = true := by
  rw [check,Bool.and_eq_true,beq_iff_eq] at hc
  obtain ⟨w,hw⟩ := rows_get hc.2 (Nat.zero_le j) (by rwa [Nat.zero_add,hc.1])
  rw [checkRow,Bool.and_eq_true,Bool.or_eq_true] at hw
  cases c with
  | false => exact ⟨_,each_iff.mp hw.1 _ hm⟩
  | true =>
    have hh := hw.2.resolve_left (by cases multi <;> simp_all)
    exact ⟨_,each_iff.mp hh _ hm⟩

end L128.Host
