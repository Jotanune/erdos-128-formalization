import Verify.Exchange
import Verify.Residual

/-! Exact pushforwards to an indexed list. A list is used in certificates
for linear-time reduction in the kernel. -/
namespace L128.Flags
open Erdos128 Residual
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] {n : Nat} {w : V → ℝ} {α : Type}

def push (w : V → ℝ) (g : V → Nat) (j : Nat) :=
  lawMean w (fun x => if g x = j then 1 else 0)

theorem push_nonneg (hw : Normalized w) (g : V → Nat) (i : Nat) :
    0 ≤ push w g i := by
  apply Finset.sum_nonneg
  intro x _
  apply mul_nonneg (hw.1 x)
  by_cases h : g x = i <;> simp [h]

theorem push_sum {g : V → Nat} (hg : ∀ x, g x < n) (w : V → ℝ) (f : Nat → ℝ) :
    ∑ i ∈ Finset.range n, push w g i * f i = lawMean w (fun x => f (g x)) := by
  simp only [push,lawMean,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  simp [mul_ite,ite_mul,hg x]

theorem mean_map (f : Nat → ℝ) (idx : α → Nat) (xs : List α) :
    mean (fun t => f (idx t)) xs = mean f (xs.map idx) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons,mean,ih]

theorem mean_snoc (f : Nat → ℝ) (xs : List Nat) (x : Nat) :
    mean f (xs ++ [x]) = mean f xs + f x := by
  induction xs with
  | nil => simp [mean]
  | cons a xs ih => simp only [List.cons_append,mean,ih,add_assoc]

theorem mean_range (f : Nat → ℝ) (n : Nat) :
    mean f (List.range n) = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp [mean]
  | succ n ih => rw [List.range_succ,mean_snoc,ih,Finset.sum_range_succ]

theorem mean_eq {xs : List α} {f g : α → ℝ} (h : ∀ x ∈ xs, f x = g x) :
    mean f xs = mean g xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [mean,mean,h x List.mem_cons_self,ih (fun t ht => h t (List.mem_cons_of_mem _ ht))]

theorem indexed_sum {idx : α → Nat} {xs : List α} (ho : xs.map idx = List.range n)
    (f : Nat → ℝ) : mean (fun t => f (idx t)) xs = ∑ i ∈ Finset.range n, f i := by
  rw [mean_map,ho,mean_range]

theorem push_mass {g : V → Nat} (hg : ∀ x, g x < n) (hw : Normalized w)
    {idx : α → Nat} {xs : List α} (ho : xs.map idx = List.range n) :
    mean (fun t => push w g (idx t)) xs = 1 := by
  rw [indexed_sum ho (push w g)]
  simpa only [mul_one,lawMean_const hw] using push_sum hg w (fun _ => 1)

def sumN : Nat → (Nat → Nat) → Nat
  | 0,_ => 0
  | n+1,f => sumN n f + f n

theorem cast_sumN (n : Nat) (f : Nat → Nat) :
    (sumN n f : ℝ) = ∑ i : Fin n, (f i.val : ℝ) := by
  rw [Fin.sum_univ_eq_sum_range (fun i => (f i : ℝ))]
  induction n with
  | zero => simp [sumN]
  | succ n ih => rw [sumN,Nat.cast_add,ih,Finset.sum_range_succ]

end
end L128.Flags
