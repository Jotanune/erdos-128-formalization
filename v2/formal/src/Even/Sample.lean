import Even.Deck

/-! Local flag readings. Only vertices from the common roots and
the indicated wing occur in each index, even for coincident images. -/
namespace L128.Bound23.Even
open Erdos128 Host Flags
open scoped Classical

variable {α V : Type*} {r k : Nat} {d : Deck}

def gather {n : Nat} (f : Fin n → Nat) : (i : Nat) → i ≤ n → Nat
  | 0,_ => 0
  | i+1,hi => gather f i (Nat.le_of_succ_le hi) + f ⟨i,hi⟩

def rowBits {n : Nat} (b : Fin n → Bool) : Nat :=
  gather (fun i => if b i then 1 <<< i.val else 0) n le_rfl

def inner {n : Nat} (e : Fin n → Fin n → Bool) : Nat :=
  gather (fun j => (rowBits (n:=j.val) fun i => e ⟨i.val,Nat.lt_trans i.isLt j.isLt⟩ j)
      <<< (j.val*(j.val-1)/2)) n le_rfl

def outer {r k : Nat} (e : Fin r → Fin k → Bool) : Nat :=
  gather (fun j => (rowBits (fun i => e i j)) <<< (r*j.val)) k le_rfl

def rootTag (A : α → α → Bool) (x : Fin r → α) : Nat :=
  inner (fun i j => A (x i) (x j))

def flagTag (A : α → α → Bool) (x : Fin r → α) (y : Fin k → α) : Nat :=
  outer (fun i j => A (x i) (y j)) + (rootTag A y <<< (r*k))

def observe (r k : Nat) (d : Deck) (A : α → α → Bool) (x : Fin (r+(k+k)) → α) : Nat :=
  let z := first (k+k) x
  match d.find (rootTag A z) with
  | none => zeroWord
  | some a => a.word (flagTag A z (first k (last r x))) (flagTag A z (last k (last r x)))

theorem observed (r k : Nat) (d : Deck) (A : α → α → Bool) (x : Fin (r+(k+k)) → α) :
    observe r k d A x =
      d.word (rootTag A (first (k+k) x)) (flagTag A (first (k+k) x) (first k (last r x)))
        (flagTag A (first (k+k) x) (last k (last r x))) := by
  simp only [observe,Deck.word]
  cases h : d.find (rootTag A (first (k+k) x)) <;> rfl

theorem Deck.Valid.observed_bound (hd : d.Valid)
    (r k : Nat) (A : α → α → Bool) (x : Fin (r+(k+k)) → α) :
    small 2 (observe r k d A x) := by
  rw [observed]
  exact hd.bound _ _ _

/-- It suffices to realize adjacency. No injectivity of the sampled
tuple is required. -/
theorem observation_map {A : α → α → Bool} {B : V → V → Bool}
    (x : Fin (r+(k+k)) → α) (y : Fin (r+(k+k)) → V)
    (he : ∀ i j, A (x i) (x j) = B (y i) (y j)) :
    observe r k d A x = observe r k d B y := by
  simp only [observed,first,last,flagTag,rootTag,he]

noncomputable def indicator (G : SimpleGraph V) (x y : V) : Bool := decide (G.Adj x y)

variable [Fintype V] {w : V → ℝ} {G : SimpleGraph V} {p : Nat}

theorem Deck.Valid.mean (hd : d.Valid) (hw : Normalized w) (hp : p < 14)
    (r k : Nat) (G : SimpleGraph V) :
    0 ≤ lawMean (iid w (r+(k+k))) fun x =>
        (decoded (observe r k d (indicator G) x) p 1:ℝ) := by
  rw [split_mean]
  unfold lawMean
  apply Finset.sum_nonneg
  intro x _
  refine mul_nonneg ((normalized_iid hw _).1 _) ?_
  change 0 ≤ lawMean (iid w (k+k)) fun y =>
    (decoded (observe r k d (indicator G) (Fin.append x y)) p 1:ℝ)
  rw [split_mean]
  simp only [observed,first_append,last_append]
  exact hd.positive (rootTag (indicator G) x) (iid w k) (flagTag (indicator G) x) hp

end L128.Bound23.Even
#print axioms L128.Bound23.Even.observation_map
#print axioms L128.Bound23.Even.Deck.Valid.mean
