import Bound23.Squares
import Bound23.Sweep
import Verify.Exchange

/- The field is a function of actual adjacency to an ordered tuple of roots.
   Its index table is total on all six-bit words, with unused entries allowed.
   The same tuple may contain a vertex more than once. -/
namespace L128.Bound23
open Erdos128 Host Universal Flags PSD
open scoped Classical
set_option maxHeartbeats 1300000

inductive Weighting
  | one
  | square (q : Packed)
  | matrix (f : Form)

structure Field where
  roots : ℕ
  edges : ℕ
  dim : ℕ
  g : ℕ
  idmap : Packed
  plus : Packed
  weighting : Weighting

def Field.test (f : Field) : Bool :=
  decide (0 < f.dim ∧ 0 < f.g ∧ 0 < f.roots ∧ f.roots ≤ 6) &&
  each 64 (fun m => decide (f.idmap.read m < f.dim)) &&
  each f.dim (fun i => decide (f.plus.read i ≤ 2*f.g)) &&
  match f.weighting with
  | .one => decide (f.roots = 6 ∧ f.g = 96)
  | .square _ => decide (f.roots = 4 ∧ f.g = 48)
  | .matrix a => decide (f.roots = 4 ∧ f.g = 48 ∧ a.dim = f.dim)

def Weighting.correct : Weighting → Prop
  | .matrix a => a.pos
  | _ => True

def Field.Valid (f : Field) : Prop := f.test = true ∧ f.weighting.correct

noncomputable section
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {w : V → ℝ}
variable {f : Field} {q : Rule} {t : ℝ}

def incidence (G : SimpleGraph V) (x y : V) : ℕ := if G.Adj x y then 1 else 0
def rootMask (n : ℕ) (G : SimpleGraph V) (r : ℕ → V) (v : V) : ℕ :=
  (∑ i ∈ Finset.range n, incidence G (r i) v * 2^i) % 64

def Field.index (f : Field) (G : SimpleGraph V) (r : ℕ → V) (v : V) : ℕ :=
  f.idmap.read (rootMask f.roots G r v)

def Field.frac (f : Field) (i : ℕ) : ℝ := f.plus.read i / (2*(f.g:ℝ))

def Field.portion (f : Field) (G : SimpleGraph V) (w : V → ℝ) (r : ℕ → V) (v : V) : ℝ :=
  w v * f.frac (f.index G r v)

def imbalance (P : V → ℝ) : ℝ := 2 * ∑ v, P v - 1

theorem balance_mass (P : V → ℝ) : ∑ v, P v = (1+imbalance P)/2 := by
  unfold imbalance
  ring

theorem Field.totals (h : f.test = true) :
    0 < f.g ∧ 0 < f.roots ∧ (∀ m < 64, f.idmap.read m < f.dim) ∧
    ∀ i < f.dim, f.plus.read i ≤ 2*f.g := by
  simp only [test,Bool.and_eq_true,decide_eq_true_eq,each_iff] at h
  exact ⟨h.1.1.1.2.1,h.1.1.1.2.2.1,h.1.1.2,h.1.2⟩

theorem Field.index_lt (h : f.test = true) (G : SimpleGraph V) (r : ℕ → V) (v : V) :
    f.index G r v < f.dim := (totals h).2.2.1 _ (Nat.mod_lt _ (by decide : 0 < 64))

theorem Field.buy (h : f.test = true) (G : SimpleGraph V) (hw : Normalized w)
    (r : ℕ → V) : Subweight w (f.portion G w r) := by
  have hp : (0:ℝ) < f.g := by exact_mod_cast (totals h).1
  intro v
  have hx : (f.plus.read (f.index G r v):ℝ) ≤ 2*(f.g:ℝ) := by
    exact_mod_cast (totals h).2.2.2 _ (index_lt h G r v)
  have he : f.frac (f.index G r v) ≤ 1 := (div_le_one (by positivity)).mpr hx
  exact ⟨mul_nonneg (hw.1 v) (div_nonneg (Nat.cast_nonneg _) (by positivity)),
    mul_le_of_le_one_right (hw.1 v) he⟩

def Weighting.fee (n : ℕ) (m : ℕ → ℝ) : Weighting → ℝ
  | .one => 1
  | .square q => (∑ i ∈ Finset.range n, (q.signed i:ℝ)*m i)^2
  | .matrix a => mult a.vector (fun i => m i)

def Weighting.buffer (n : ℕ) (m : ℕ → ℝ) (d : ℝ) (u : Weighting) : ℝ :=
  match u with
  | .matrix a =>
    let p : Fin a.dim → ℝ := fun i => m i
    (quad (a.mat a.X) p + d^2 * quad (a.mat a.V) p)/2
  | _ => u.fee n m * |d|

theorem Weighting.bounds {u : Weighting} (h : u.correct) (n : ℕ) (m : ℕ → ℝ) (d : ℝ) :
    0 ≤ u.fee n m ∧ u.fee n m * |d| ≤ u.buffer n m d := by
  cases u with
  | one => exact ⟨zero_le_one,le_rfl⟩
  | square q => exact ⟨sq_nonneg _,le_rfl⟩
  | matrix a => exact ⟨mult_nonneg _ _,a.absolute h _ _⟩

def Field.cost (f : Field) (G : SimpleGraph V) (w : V → ℝ) (r : ℕ → V) :=
  let P := f.portion G w r
  let d := imbalance P
  let m := push w (f.index G r)
  quote G P r d (f.weighting.fee f.dim m) (f.weighting.buffer f.dim m d)

theorem graph_charge (hf : f.Valid) (hq : q.test = true)
    (tf : TriangleFree G) (hw : Normalized w) (ce : NoCheapHalf G w (23/1000))
    (r : ℕ → V) (ht : 0 ≤ t) (hu : t ≤ 1)
    (he : density G w = linear t (q.lo/10000) (q.hi/10000)) :
    0 ≤ q.eval t (f.cost G w r) := by
  have hh := Weighting.bounds hf.2 f.dim (push w (f.index G r)) (imbalance (f.portion G w r))
  exact physical_payment hq tf hw ce (Field.buy hf.1 G hw r) (balance_mass _) r hh.1 hh.2 ht hu he

def Field.matches (f : Field) (G : SimpleGraph V) (r : ℕ → V) : Prop :=
  ∀ i < f.roots, ∀ j < f.roots, G.Adj (r i) (r j) ↔ edge f.edges i j = true

def Field.rooted (f : Field) (G : SimpleGraph V) (w : V → ℝ) (q : Rule) (t : ℝ) : ℝ :=
  if h : 0 < f.roots then
    lawMean (iid w f.roots) fun a =>
      let r := fun j => a ⟨j%f.roots,Nat.mod_lt _ h⟩
      if f.matches G r then q.eval t (f.cost G w r) else 0
  else 0

theorem rooted_charge (hf : f.Valid) (hq : q.test = true)
    (tf : TriangleFree G) (hw : Normalized w) (ce : NoCheapHalf G w (23/1000))
    (ht : 0 ≤ t) (hu : t ≤ 1)
    (he : density G w = linear t (q.lo/10000) (q.hi/10000)) :
    0 ≤ f.rooted G w q t := by
  unfold Field.rooted
  rw [dif_pos (Field.totals hf.1).2.1]
  apply Finset.sum_nonneg
  intro a _
  apply mul_nonneg ((normalized_iid hw _).1 a)
  dsimp only
  split_ifs
  · exact graph_charge hf hq tf hw ce _ ht hu he
  · exact le_rfl

end
end L128.Bound23
#print axioms L128.Bound23.Field.buy
#print axioms L128.Bound23.graph_charge
#print axioms L128.Bound23.rooted_charge
