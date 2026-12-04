import Main_VegaDegreeRounding
import Main_VegaDegreeTemplates
import Inertia_Fibres

open Finset R3Spectral
namespace SparseHalfSuite.VegaDegree
open Cuts FiniteCheck Regular

abbrev Adj (n : ℕ) := Fin n → Fin n → Bool

structure TriangleFree {n : ℕ} (a : Adj n) : Prop where
  symmetric : ∀ i j,a i j=a j i
  loopless : ∀ i,a i i=false
  triangle : ∀ i j k,a i j=true → a j k=true → a k i=false

def degree {n : ℕ} (a : Adj n) (i : Fin n) : ℕ := ∑ j,(a i j).toNat

theorem flag_le {x y : Bool} (h : x≤y) : x.toNat ≤ y.toNat := by
  cases x <;> cases y <;> first | decide | exact False.elim ((by decide : ¬true≤false) h)

theorem bit_order {n : ℕ} {a b : Adj n} (le : a ≤ b) (i j : Fin n) :
    realMatrix a i j ≤ realMatrix b i j := by
  have h := le i j
  unfold realMatrix
  cases e : a i j <;> cases f : b i j <;> simp_all
  exact False.elim ((by decide : ¬true≤false) h)

theorem degree_mono {n : ℕ} {a b : Adj n} (le : a ≤ b) (i : Fin n) :
    degree a i ≤ degree b i := sum_le_sum (fun j _=>flag_le (le i j))

theorem ordinary_row {n : ℕ} (a : Adj n) (i : Fin n) :
    row (realMatrix a) (uniform (Fin n)) i=(degree a i:ℝ)/(n:ℝ) := by
  unfold row degree realMatrix uniform
  simp only [orderR,Fintype.card_fin,Nat.cast_sum,div_eq_mul_inv,one_mul,sum_mul]
  apply sum_congr rfl
  intro j _
  cases k : a i j <;> simp [k]

theorem projected_floor {n h : ℕ} [NeZero n] {a : Adj n} (φ : Fin n → Fin h)
    (onto : Function.Surjective φ) (A : M (Fin h)) (hom : ∀ i j,realMatrix a i j ≤ A (φ i) (φ j))
    (floor : ∀ i,13*n ≤ 38*degree a i) :
    ∀ x, (13:ℝ)/38 ≤ row A (push φ (uniform (Fin n))) x := by
  intro x
  obtain ⟨i,rfl⟩:=onto x
  have N : 0<(n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have old : (13:ℝ)/38 ≤ row (realMatrix a) (uniform (Fin n)) i := by
    rw [ordinary_row]
    apply (div_le_div_iff₀ (by norm_num) N).mpr
    exact_mod_cast (show 13*n ≤ degree a i*38 by simpa [Nat.mul_comm] using floor i)
  apply le_trans old
  have op : row A (push φ (uniform (Fin n))) (φ i) =
      ∑ j, uniform (Fin n) j * A (φ i) (φ j) := by
    simpa [row,mul_comm] using push_test φ (uniform (Fin n)) (A (φ i))
  rw [op]
  unfold row
  apply sum_le_sum
  intro j _
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (hom i j) (uniform_capacity.1 j)

theorem sparse_subgraph {n : ℕ} {a b : Adj n} (le : a ≤ b) (goal : SparseSubset b) : SparseSubset a := by
  obtain ⟨S,card,bound⟩:=goal
  refine ⟨S,card,le_trans (Nat.mul_le_mul_left 25 ?_) bound⟩
  unfold twiceSpanned bill
  apply sum_le_sum;intro i _
  apply sum_le_sum;intro j _
  have sub:=le i j
  cases aij : a i j <;> cases bij : b i j <;> simp_all
  exact False.elim ((by decide : ¬true≤false) sub)

end SparseHalfSuite.VegaDegree
#print axioms SparseHalfSuite.VegaDegree.projected_floor
#print axioms SparseHalfSuite.VegaDegree.sparse_subgraph
#print axioms SparseHalfSuite.VegaDegree.bit_order
#print axioms SparseHalfSuite.VegaDegree.degree_mono
#print axioms SparseHalfSuite.VegaDegree.flag_le
#print axioms SparseHalfSuite.VegaDegree.ordinary_row
