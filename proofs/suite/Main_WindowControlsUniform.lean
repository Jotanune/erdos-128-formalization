import Main_WindowControlsSubsets
namespace SparseHalfSuite.CriticalControls.Subsets
open Finset R3Spectral Regular FiniteCheck BigOperators

theorem even_bill {n : ℕ} (adj : Fin n→Fin n→Bool) (s : Finset (Fin n)) :
    FiniteCheck.bill adj (fun i => if i∈s then 2 else 0)=4*edges (fun i j => if adj i j then 1 else 0) s := by
  have item (i j : Fin n) :
      (if adj i j then (if i∈s then 2 else 0)*(if j∈s then 2 else 0) else 0)=
        (if i∈s then if j∈s then 4*(if adj i j then 1 else 0) else 0 else 0) := by
    split_ifs <;>rfl
  have outer (i : Fin n) :
      (∑ j, if i∈s then if j∈s then 4*(if adj i j then 1 else 0) else 0 else 0) =
      (if i∈s then ∑ j∈s, 4*(if adj i j then 1 else 0) else 0) := by
    by_cases h : i∈s <;> simp [h,Finset.sum_ite_mem]
  unfold FiniteCheck.bill edges
  simp_rw [item,outer]
  simp only [Finset.sum_ite_mem,Finset.univ_inter,Finset.mul_sum]

/-- Every extreme half of a uniform even-order graph is a set. The integer
bound on the sum of *ordered* adjacency entries gives the once-counted energy. -/
theorem even_uniform_lower {n : ℕ} [NeZero n] (adj : Fin n→Fin n→Bool)
    (sy : ∀ i j,adj i j=adj j i) (di : ∀ i,adj i i=false) {k l : ℕ} (nk : n=2*k)
    (lower : ∀ s : Finset (Fin n), s.card=k → l≤edges (fun i j => if adj i j then 1 else 0) s) :
    (l:ℝ)/(2*(n:ℝ)^2)≤beta (realMatrix adj) (uniform (Fin n)) := by
  have sym : symm (realMatrix adj) := fun i j=>by simp [realMatrix,sy i j]
  have ir : ∀ i,realMatrix adj i i=0 := fun i=>by simp [realMatrix,di]
  have nn : ∀ i j,0≤realMatrix adj i j := fun i j=>by dsimp [realMatrix];split <;> norm_num
  obtain ⟨r,cap,ma,one,ef⟩:=lattice_optimum sym ir nn
  rw [Fintype.card_fin] at ma
  have ev := even_digits (show Even n from ⟨k,by omega⟩) r cap ma one
  let s := univ.filter (fun i => r i=2)
  have shape (i : Fin n) : r i=if i∈s then 2 else 0 := by
    simp only [s,mem_filter,mem_univ,true_and]
    have := cap i;have := ev i
    split_ifs <;> omega
  have ss : s.card=k := by
    have q : (∑ i,r i)=s.card*2 := by
      calc
        (∑ i,r i) = ∑ i, (if i∈s then (2:Nat) else 0) := Finset.sum_congr rfl fun i _ => shape i
        _ = s.card*2 := by simp [Finset.sum_ite_mem]
    omega
  have bound : 4*l≤FiniteCheck.bill adj r := by
    rw [show r=(fun i => if i∈s then 2 else 0) from funext shape,even_bill]
    exact Nat.mul_le_mul_left 4 (lower s ss)
  rw [ef]
  simp only [orderR,Fintype.card_fin]
  rw [quota_cost]
  have hn : (0:ℝ)<n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have hv : (4:ℝ)*l≤(FiniteCheck.bill adj r:ℝ) := by exact_mod_cast bound
  calc
    (l:ℝ)/(2*(n:ℝ)^2) = (4*(l:ℝ))/(8*(n:ℝ)^2) := by ring
    _ ≤ _ := div_le_div_of_nonneg_right hv (by positivity)

#print axioms SparseHalfSuite.CriticalControls.Subsets.even_bill
#print axioms SparseHalfSuite.CriticalControls.Subsets.even_uniform_lower
end SparseHalfSuite.CriticalControls.Subsets
