import Inertia_OddCycleFrame
open Finset R3Spectral
namespace SparseHalfSuite.CycleIndex
open Schur
noncomputable section

def pushLinear {I J : Type} [Fintype I] [DecidableEq J] (φ : I→J) : V I→ₗ[ℝ]V J where
  toFun := push φ
  map_add' := by
    intro x y;funext j;simp only [push,Pi.add_apply,←sum_add_distrib]
    apply sum_congr rfl;intro i _;split <;> simp_all
  map_smul' := by
    intro k x;funext j;simp only [push,Pi.smul_apply,smul_eq_mul,mul_sum]
    apply sum_congr rfl;intro i _;split <;> simp_all

theorem index_pull {I J : Type} [Fintype I] [Fintype J] [DecidableEq J] (A : M J) (φ : I→J)
    (d : ℕ) (index : IndexAtMost d (fun x=>form A x x)) :
    IndexAtMost d (fun x=>form (fun i j=>A (φ i) (φ j)) x x) := by
  rintro ⟨L,negative⟩
  apply index
  refine ⟨(pushLinear φ).comp L,fun x nonzero=>?_⟩
  have eq := push_energy φ A (L x)
  unfold energy R4Rounding.cost at eq
  change form A (push φ (L x)) (push φ (L x))<0
  linarith only [eq,negative x nonzero]

def cycle {n : ℕ} (i j : Fin n) : ℝ :=
  if i.val+1=j.val ∨ j.val+1=i.val ∨ (i.val=0 ∧ j.val+1=n) ∨ (j.val=0 ∧ i.val+1=n) then 1 else 0

theorem without_long_cycle {J : Type} [Fintype J] [DecidableEq J] (A : M J)
    (index : IndexAtMost 3 (fun x=>form A x x)) {n : ℕ} (odd : Odd n)
    (φ : Fin n→J) (induced : ∀ i j,A (φ i) (φ j)=cycle i j) : n≤5 := by
  have localIndex := index_pull A φ 3 index
  rw [show (fun i j=>A (φ i) (φ j))=cycle from funext (fun i=>funext (induced i))] at localIndex
  obtain ⟨k,eq⟩ := odd
  by_contra! order
  by_cases seven : n=7
  · clear eq
    subst n
    have same : (@cycle 7)=(fun i j=>(kernelZ true i j:ℝ)) := by
      funext i j;unfold cycle kernelZ
      by_cases h : i.val+1=j.val ∨ j.val+1=i.val ∨ (i.val=0 ∧ j.val+1=7) ∨ (j.val=0 ∧ i.val+1=7)
      · rw [if_pos h,if_pos (by simp only [true_and];omega)];norm_num
      · rw [if_neg h,if_neg (by simp only [true_and];omega)];norm_num
    rw [same] at localIndex
    exact four_negative true localIndex
  · have large : 9≤n := by omega
    let ψ (i : Fin 8) : Fin n := ⟨i.val,by omega⟩
    have part := index_pull (@cycle n) ψ 3 localIndex
    have same : (fun i j=>cycle (ψ i) (ψ j))=(fun i j=>(kernelZ false i j:ℝ)) := by
      funext i j;unfold cycle kernelZ;dsimp [ψ]
      have ai : i.val+1≠n := by omega
      have aj : j.val+1≠n := by omega
      by_cases p : i.val+1=j.val <;> by_cases q : j.val+1=i.val <;> simp [p,q,ai,aj]
    rw [same] at part
    exact four_negative false part
end
end SparseHalfSuite.CycleIndex
#print axioms SparseHalfSuite.CycleIndex.index_pull
#print axioms SparseHalfSuite.CycleIndex.without_long_cycle
