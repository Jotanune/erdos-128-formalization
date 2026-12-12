import Projection.Integral
import Projection.Lookup

namespace L128.Bound23.Price.Projection
open Erdos128 Host Host.Plain Flags
open scoped Classical
noncomputable section
set_option warningAsError true
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
universe u
variable {V : Type u} {G : SimpleGraph V} {w : V → ℝ}


variable {r s : ℕ} {a : Matrix}

def adjacency (G : SimpleGraph V) (x : Fin r → V) : Matrix := fun i j=>
  if hi : i < r then if hj : j < r then decide (G.Adj (x ⟨i,hi⟩) (x ⟨j,hj⟩)) else false else false

theorem adjacency_fits (G : SimpleGraph V) (x : Fin r → V) : Fits G x (adjacency G x) := by
  intro i j
  simp [adjacency]

theorem score_eq {x : Fin r → V} (h : Fits G x a) :
    score r (adjacency G x) = score r a :=
  both_fit (τ:=Equiv.refl _) (σ:=Equiv.refl _) (adjacency_fits G x) h

def marginal (r : ℕ) (D : ℕ→ℕ) (G : SimpleGraph V) (w : V→ℝ) [Fintype V] (A : ℕ → ℝ) :=
  lawMean (iid w r) (fun x=>A (D (score r (adjacency G x))))

def asType (r : ℕ) (D : ℕ→ℕ) (a : Matrix) (d : ℕ) :=
  D (score r (fun i j=>a (pos d i) (pos d j)))

def carrier (r : ℕ) (D : ℕ→ℕ) (G : SimpleGraph V)
    (A : ℕ → ℝ) (H : (Fin (1+s)→V)→ℝ) (x : Fin (r+(1+s))→V) :=
  A (D (score r (adjacency G (first (1+s) x))))*H (last r x)

def erase (r : ℕ) (D : ℕ→ℕ) (ds : List ℕ) (a : Matrix) :=
  ds.map fun d=>(asType r D a d,a (pos d r) (pos d (r+1)))

def charges (A : ℕ → ℝ) (B : Bool→ℝ) (ds : List (ℕ×Bool)) :=
  (ds.map fun p=>A p.1*B p.2).sum


end
end L128.Bound23.Price.Projection
#print axioms L128.Bound23.Price.Projection.adjacency_fits
#print axioms L128.Bound23.Price.Projection.score_eq
