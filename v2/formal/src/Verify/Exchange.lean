import Verify.Flags
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Pi

/-! Exchangeable sampling with replacement and exact marginalization.
The base vertices need not be distinct. -/
namespace L128.Flags
open Erdos128
open scoped Classical
noncomputable section
variable {n : Nat} {V W I : Type*} [Fintype V] [Fintype W] [Fintype I] {w : V → ℝ}

def iid (w : V → ℝ) (n : Nat) (x : Fin n → V) : ℝ := ∏ i, w (x i)

theorem normalized_iid (hw : Normalized w) (n : Nat) : Normalized (iid w n) := by
  refine ⟨fun x => Finset.prod_nonneg (fun _ _ => hw.1 _),?_⟩
  have h := Fintype.prod_sum (κ := fun _ : Fin n => V) (fun _ => w)
  unfold iid
  rw [← h]
  simp [hw.2]

theorem exchange (w : V → ℝ) (f : (Fin n → V) → ℝ) (σ : Equiv.Perm (Fin n)) :
    lawMean (iid w n) (fun x => f (fun i => x (σ i))) = lawMean (iid w n) f := by
  apply Fintype.sum_equiv (Equiv.arrowCongr σ.symm (Equiv.refl V))
  intro x
  change iid w n x * f (fun i => x (σ i)) = iid w n (fun i => x (σ i)) * f (fun i => x (σ i))
  exact congrArg (· * f (fun i => x (σ i))) (Equiv.prod_comp σ (fun i => w (x i))).symm

theorem peel (w : V → ℝ) (f : (Fin (n+1) → V) → ℝ) :
    lawMean (iid w (n+1)) f =
      lawMean w (fun v => lawMean (iid w n) (fun x => f (Fin.cons (α := fun _ => V) v x))) := by
  unfold lawMean
  rw [← (Fin.consEquiv (fun _ : Fin (n+1) => V)).sum_comp
      (fun x => iid w (n+1) x * f x),Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro v _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [← mul_assoc]
  congr 1
  unfold iid
  rw [Fin.prod_univ_succ]
  simp only [Fin.consEquiv_apply,Fin.cons_zero,Fin.cons_succ]

theorem avg_sum (w : V → ℝ) (f : V → I → ℝ) :
    lawMean w (fun v => ∑ i, f v i) = ∑ i, lawMean w (fun v => f v i) := by
  simp only [lawMean,Finset.mul_sum]
  exact Finset.sum_comm

theorem avg_reindex (w : V → ℝ) (f : V → W → ℝ) (p : W → ℝ) :
    lawMean w (fun v => lawMean p (f v)) =
      lawMean p (fun u => lawMean w (fun v => f v u)) := by
  simp only [lawMean,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem sum3_perm (σ : Equiv.Perm I) (f : I → I → I → ℝ) :
    (∑ i, ∑ j, ∑ k, f (σ i) (σ j) (σ k)) = ∑ i, ∑ j, ∑ k, f i j k := by
  apply Fintype.sum_equiv σ
  intro i
  apply Fintype.sum_equiv σ
  intro j
  exact Equiv.sum_comp σ (f (σ i) (σ j))

omit [Fintype I] in
theorem map_three {a b c i j k : I} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    ∃ σ : Equiv.Perm I, σ a = i ∧ σ b = j ∧ σ c = k := by
  let s := Equiv.swap a i
  have h₁ : s a = i := Equiv.swap_apply_left a i
  let t := s.trans (Equiv.swap (s b) j)
  have h₂ : t a = i := by
    change Equiv.swap (s b) j (s a) = i
    rw [Equiv.swap_apply_of_ne_of_ne (s.injective.ne hab) (h₁ ▸ hij : s a ≠ j)]
    exact h₁
  have h₃ : t b = j := Equiv.swap_apply_left (s b) j
  refine ⟨t.trans (Equiv.swap (t c) k),?_,?_,Equiv.swap_apply_left _ _⟩
  · change Equiv.swap (t c) k (t a) = i
    rw [Equiv.swap_apply_of_ne_of_ne (t.injective.ne hac) (by rwa [h₂])]
    exact h₂
  · change Equiv.swap (t c) k (t b) = j
    rw [Equiv.swap_apply_of_ne_of_ne (t.injective.ne hbc) (by rwa [h₃])]
    exact h₃

theorem marginal3 (hw : Normalized w) (f : V → V → V → ℝ)
    (a b c : Fin (n+3)) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    lawMean (iid w (n+3)) (fun x => f (x a) (x b) (x c)) =
      lawMean w (fun i => lawMean w (fun j => lawMean w (f i j))) := by
  let i : Fin (n+3) := 0
  let j : Fin (n+3) := Fin.succ (0 : Fin (n+2))
  let k : Fin (n+3) := Fin.succ (Fin.succ (0 : Fin (n+1)))
  obtain ⟨σ,ha,hb,hc⟩ := map_three (a := i) (b := j) (c := k)
    (by simp [i,j]) (by intro h; have h' := congrArg Fin.val h; change (0:ℕ) = 2 at h'; omega)
    (by intro h; have h' := congrArg Fin.val h; change (1:ℕ) = 2 at h'; omega) hab hac hbc
  have he := exchange w (fun x => f (x i) (x j) (x k)) σ
  simp only [ha,hb,hc] at he
  rw [he,peel]
  simp only [i,j,k,Fin.cons_zero,Fin.cons_succ]
  simp_rw [peel (n := n+1),Fin.cons_zero,Fin.cons_succ,peel (n := n),Fin.cons_zero,
    lawMean_const (normalized_iid hw n)]

end
end L128.Flags
#print axioms L128.Flags.marginal3
