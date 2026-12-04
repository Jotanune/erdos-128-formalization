import Finite_Half_Check

open Finset R3Spectral
namespace SparseHalfSuite.VegaDegree
open FiniteCheck Regular

/-- Twice the number of edges spanned by S when the matrix is symmetric and loopless. -/
def twiceSpanned {n : ℕ} (a : Fin n → Fin n → Bool) (S : Finset (Fin n)) : ℕ :=
  bill a (fun i => if i∈S then 1 else 0)

def SparseSubset {n : ℕ} (a : Fin n → Fin n → Bool) : Prop :=
  ∃ S : Finset (Fin n), S.card = n/2 ∧ 25*twiceSpanned a S ≤ n^2

/-- Discard the sole partial vertex of an extreme half. This handles both
parities without assuming that n or an individual shore order is even. -/
theorem round_uniform {n : ℕ} [NeZero n] (a : Fin n → Fin n → Bool)
    (sym : ∀ i j,a i j=a j i) (diag : ∀ i,a i i=false)
    (bound : beta (realMatrix a) (uniform (Fin n)) ≤ 1/50) : SparseSubset a := by
  classical
  have pos : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have sy : symm (realMatrix a) := fun i j=>by simp [realMatrix,sym i j]
  have di : ∀ i,realMatrix a i i=0 := fun i=>by simp [realMatrix,diag]
  have nn : ∀ i j,0≤realMatrix a i j := fun i j=>by unfold realMatrix; split <;> norm_num
  obtain ⟨r,lim,total,unique,optimal⟩:=lattice_optimum sy di nn
  let S := univ.filter (fun i => r i=2)
  let T := univ.filter (fun i => r i=1)
  have one : T.card≤1 := (Finset.card_le_one).mpr (fun i hi j hj =>
    unique i j (mem_filter.mp hi).2 (mem_filter.mp hj).2)
  have digits i : r i = (if i∈S then 2 else 0) + (if i∈T then 1 else 0) := by
    have rr := lim i
    by_cases two : r i=2 <;> by_cases single : r i=1 <;> simp [S,T,two,single]
    omega
  have sums := sum_congr (s₁:=univ) rfl (fun i _=>digits i)
  simp only [sum_add_distrib,sum_ite_mem,univ_inter,sum_const,card_univ,nsmul_eq_mul,mul_one] at sums
  have mass : (∑ i,r i)=n := by simpa using total
  have sc : (∑ j,r j)=S.card*2+T.card := by simpa using sums
  have part : S.card=n/2 := by omega
  let use (i : Fin n) : ℕ := if i∈S then 1 else 0
  have small i : 2*use i ≤r i := by
    by_cases inside : i∈S
    · simp [use, inside, (mem_filter.mp inside).2]
    · simp [use,inside]
  have edges : 4*twiceSpanned a S ≤ bill a r := by
    unfold twiceSpanned bill
    simp only [mul_sum]
    apply sum_le_sum;intro i _
    apply sum_le_sum;intro j _
    by_cases e : a i j
    · simp only [e,if_true]
      calc
        _ = (2*use i)*(2*use j) := by dsimp [use];ring
        _ ≤ _ := Nat.mul_le_mul (small _) (small _)
    · simp [e]
  have numeric := quota_cost a r
  have op : beta (realMatrix a) (uniform (Fin n)) = (bill a r:ℝ)/(8*(n:ℝ)^2) := by
    rw [← numeric]
    simpa [orderR] using optimal
  have hb : (bill a r:ℝ) ≤ (1/50)*(8*(n:ℝ)^2) :=
    (div_le_iff₀ (by positivity)).mp (op ▸ bound)
  have ee : 4*(twiceSpanned a S:ℝ) ≤ (bill a r:ℝ) := by exact_mod_cast edges
  refine ⟨S,part,?_⟩
  exact_mod_cast (show 25*(twiceSpanned a S:ℝ)≤(n:ℝ)^2 by linarith only [ee,hb])

end SparseHalfSuite.VegaDegree
#print axioms SparseHalfSuite.VegaDegree.round_uniform
