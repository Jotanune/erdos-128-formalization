import Verify.Split
import Verify.PSD

/-! Lifting flag products to matrices indexed by a host catalogue. -/
namespace L128.Host
open Erdos128 Flags PSD
noncomputable section
variable {V I : Type*} [Fintype V] [Fintype I] {G : SimpleGraph V} {S : Set V}
    {w : V → ℝ} {r k : Nat} {b : Book}

omit [Fintype I] in
theorem weighted_product (w : V → ℝ) (f : (Fin r → V) → I → (Fin k → V) → ℝ)
    (weight : (Fin r → V) → ℝ) (i j : I) :
    lawMean (iid w (r+(k+k))) (fun x => weight (first (k+k) x) * sameRoots r k f i j x) =
      Flags.joint (fun x => iid w r x * weight x) (iid w k) f i j := by
  rw [split_mean,joint_gram]
  simp only [sameRoots,first_append,last_append]
  unfold lawMean
  apply Finset.sum_congr rfl
  intro x _
  have ht := disjoint w (f x i) (f x j)
  unfold lawMean at ht
  dsimp only
  rw [← ht]
  simp only [Finset.mul_sum,mul_assoc,mul_left_comm]

def averageMatrix (P : Nat → ℝ) (size : Nat) (A : Nat → I → I → ℝ) (i j : I) :=
  ∑ t ∈ Finset.range size, P t * A t i j

/-- Tabulated entries are sums over all permutations divided by n!.
The root weight may depend on the fixed graph and the individual roots. -/
theorem Chart.gram (c : Chart G S b (r+(k+k))) (hw : Normalized w)
    (weight : (Fin r → V) → ℝ) (hn : ∀ x, 0 ≤ weight x)
    (f : (Fin r → V) → I → (Fin k → V) → ℝ) (A : Nat → I → I → ℝ)
    (hs : ∀ t < b.size, ∀ x : Fin (r+(k+k)) → V, Realizes G S x (b.get t) →
      ∀ i j, ((r+(k+k)).factorial:ℝ) * A t i j =
        ∑ σ : Equiv.Perm (Fin (r+(k+k))),
          weight (first (k+k) (fun l => x (σ l))) * sameRoots r k f i j (fun l => x (σ l))) :
    Semidefinite (averageMatrix (c.P w) b.size A) := by
  have he : averageMatrix (c.P w) b.size A =
      Flags.joint (fun x => iid w r x * weight x) (iid w k) f := by
    funext i j
    have e := c.symmetrize w
      (fun x => weight (first (k+k) x) * sameRoots r k f i j x)
      (fun t => ((r+(k+k)).factorial:ℝ) * A t i j)
      (fun t ht x hx => hs t ht x hx i j)
    rw [weighted_product] at e
    apply mul_left_cancel₀ (show ((r+(k+k)).factorial : ℝ) ≠ 0 by positivity)
    rw [← e,averageMatrix,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
  rw [he]
  exact flag_psd _ (fun x => mul_nonneg ((normalized_iid hw _).1 x) (hn x)) _ _

end
end L128.Host
#print axioms L128.Host.Chart.gram
