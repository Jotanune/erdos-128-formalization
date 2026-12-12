import Projection.Ink

namespace L128.Bound23.Price.Projection
open Erdos128 Host Host.Plain Flags
open scoped Classical
noncomputable section
set_option warningAsError true
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
universe u
variable {V : Type u} {G : SimpleGraph V} {w : V → ℝ}


/-- The extension is encoded in the order of the free positions. Products
with two free pairs keep their two internal bits, never the four cross bits.
For two singletons the edge joining them is recorded separately. -/
def alphabet (r m : ℕ) (fan inside : Matrix) :=
  (accumulate m fun i=>2^(r*i)*(accumulate r fun j=>if fan j i then 2^j else 0)) +
  2^(r*m)*(accumulate m fun i=>accumulate m fun j=>
    if i<j ∧ inside i j=true then 2^(pairIndex m i j) else 0)

def atomBit (r : ℕ) (a i j : ℕ) := a.testBit (r*j+i)
def localBit (r m a i j : ℕ) :=
  if i=j then false else a.testBit (r*m+pairIndex m i j)

def rearrange (r m a : ℕ) (f g : ℕ→ℕ) :=
  alphabet r m (fun i j=>atomBit r a (f i) (g j))
    (fun i j=>localBit r m a (g i) (g j))

def touches (G : SimpleGraph V) {r m : ℕ} (a : Fin r→V) (z : Fin m→V) : Matrix := fun i j=>
  if hi : i<r then if hj : j<m then decide (G.Adj (a ⟨i,hi⟩) (z ⟨j,hj⟩))
                   else false else false

def spell (G : SimpleGraph V) {r m : ℕ} (a : Fin r→V) (z : Fin m→V) :=
  alphabet r m (touches G a z) (adjacency G z)

def crossing (G : SimpleGraph V) {m : ℕ} (a b : Fin m→V) :=
  if h : m=1 then decide (G.Adj (a ⟨0,by omega⟩) (b ⟨0,by omega⟩)) else false

abbrev Fee := ℕ → ℕ → ℕ → Bool → ℝ

variable {r m : ℕ}

/-- Only an exact labelled root match is charged. The numeric invariant
selects a possible type, and no correctness on an unseen root label is needed. -/
def applyAt (T : Book) (D : ℕ→ℕ) (G : SimpleGraph V) (q : Fee)
    (a : Fin r→V) (x y : Fin m→V) :=
  let h:=D (score r (adjacency G a))
  if Fits G a (edge (T.get h)) then
    q h (spell G a x) (spell G a y) (crossing G x y)
  else 0

def invoice (r m : ℕ) (T : Book) (D : ℕ→ℕ) (G : SimpleGraph V) (q : Fee)
    (x : Fin (r+(m+m))→V) :=
  applyAt T D G q (first (m+m) x) (foot false x) (foot true x)

def Safe (r m : ℕ) (T : Book) (G : SimpleGraph V) (w : V→ℝ) [Fintype V] (q : Fee) :=
  ∀ (h : ℕ) (a : Fin r→V), Fits G a (edge (T.get h)) →
   0 ≤ lawMean (iid w m) (fun x=>lawMean (iid w m) (fun y=>
    q h (spell G a x) (spell G a y) (crossing G x y)))

theorem safe_invoice [Fintype V] (hw : Normalized w)
    {T : Book} {q : Fee} (h : Safe r m T G w q) (D : ℕ→ℕ) :
    0 ≤ lawMean (iid w (r+(m+m))) (invoice r m T D G q) := by
  rw [Flags.split_mean]
  unfold lawMean
  apply Finset.sum_nonneg
  intro a _
  refine mul_nonneg ((normalized_iid hw _).1 _) ?_
  change 0 ≤ lawMean (iid w (m+m)) (fun y=>invoice r m T D G q (Fin.append a y))
  rw [Flags.split_mean]
  simp only [invoice,foot,first_append,last_append,Bool.false_eq_true,↓reduceIte]
  unfold applyAt
  by_cases hh : Fits G a (edge (T.get (D (score r (adjacency G a)))))
  · simpa only [hh,↓reduceIte] using h _ a hh
  · simp [hh,lawMean]

theorem square_invoice [Fintype V] (r m : ℕ) (T : Book) (G : SimpleGraph V) (w : V→ℝ)
    {k : Blocks} (hk : k.Marked 0 k.grids.size)
    (rate : ℕ→ℕ) (id : ℕ→ℕ→ℕ) :
    Safe r m T G w (fun h a b _=>rate h * (k.cost (id h a) (id h b):ℝ)) := by
  intro h a _
  have hn := Blocks.positive hk (Fin m→V) (iid w m) (fun z=>id h (spell G a z))
  simp only [lawMean_smul]
  exact mul_nonneg (by positivity) hn

end
end L128.Bound23.Price.Projection
#print axioms L128.Bound23.Price.Projection.safe_invoice
#print axioms L128.Bound23.Price.Projection.square_invoice
