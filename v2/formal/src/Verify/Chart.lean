import Verify.Extension
import Verify.Pushforward

/-! A choice of host and ordering for every tuple. All subsequent
identities will hold for every such choice. -/
namespace L128.Host
open Erdos128 Flags
noncomputable section
universe u
variable {V : Type u} {n : Nat} {b : Book} {G : SimpleGraph V} {S : Set V}

structure Chart (G : SimpleGraph V) (S : Set V) (b : Book) (n : Nat) where
  idx : (Fin n → V) → Nat
  perm : (Fin n → V) → Equiv.Perm (Fin n)
  bound : ∀ x, idx x < b.size
  exactGraph : ∀ x, Realizes G S (fun i => x (perm x i)) (b.get (idx x))

def chart {multi : Bool} (h : Covers.{u} multi n b) (tf : TriangleFree G)
    (hs : multi = false → S = ∅) : Chart G S b n :=
  let ht := h G S tf hs
  { idx := fun x => (ht x).choose
    perm := fun x => (ht x).choose_spec.2.choose
    bound := fun x => (ht x).choose_spec.1
    exactGraph := fun x => (ht x).choose_spec.2.choose_spec }

variable [Fintype V] {w : V → ℝ}

def Chart.P (c : Chart G S b n) (w : V → ℝ) : Nat → ℝ := push (iid w n) c.idx

theorem Chart.nonneg (c : Chart G S b n) (hw : Normalized w) (i : Nat) :
    0 ≤ c.P w i := push_nonneg (normalized_iid hw n) _ i

theorem Chart.mass (c : Chart G S b n) (hw : Normalized w) {α : Type}
    {idx : α → Nat} {xs : List α} (ho : xs.map idx = List.range b.size) :
    Residual.mean (fun p => c.P w (idx p)) xs = 1 :=
  push_mass c.bound (normalized_iid hw n) ho

theorem Chart.average (c : Chart G S b n) (w : V → ℝ) (f : Nat → ℝ) :
    ∑ i ∈ Finset.range b.size, c.P w i * f i =
      lawMean (iid w n) (fun x => f (c.idx x)) :=
  push_sum c.bound _ _

end
end L128.Host
