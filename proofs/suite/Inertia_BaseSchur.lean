import Inertia_BaseFrame
open Finset R3Spectral
namespace SparseHalfSuite.Schur
open Contacts
noncomputable section

inductive Extension where | pendant | twoStep | missing
def Extension.base : Extension→Block
  | .pendant=>Pendant.block | .twoStep=>TwoStep.block | .missing=>Missing.block
def Extension.vertices (e : Extension) := Fin e.base.rows.length
instance (e : Extension) : Fintype e.vertices := inferInstanceAs (Fintype (Fin _))
instance (e : Extension) : DecidableEq e.vertices := inferInstanceAs (DecidableEq (Fin _))
def invZ (e : Extension) (i j : e.vertices) := (e.base.doubledInverse[i.val]!)[j.val]!
def baseReal (e : Extension) : M e.vertices := fun i j=>adjacencyZ e.base i j
def invReal (e : Extension) : M e.vertices := fun i j=>(invZ e i j:ℝ)/2

theorem inverse_table (e : Extension) : ∀ i j : e.vertices,
    (∑ p : e.vertices,adjacencyZ e.base i p*invZ e p j)=(if i=j then 2 else 0) := by
  cases e <;> decide

theorem symmetric_table (e : Extension) : ∀ i j : e.vertices,
    adjacencyZ e.base i j=adjacencyZ e.base j i ∧ invZ e i j=invZ e j i := by
  cases e <;> decide

theorem inverse_real (e : Extension) (i j : e.vertices) :
    product (baseReal e) (invReal e) i j=if i=j then 1 else 0 := by
  have eq := inverse_table e i j
  unfold product baseReal invReal
  simp only [div_eq_mul_inv,←mul_assoc,←sum_mul]
  have lift : (∑ p : e.vertices,(adjacencyZ e.base i p:ℝ)*invZ e p j)=
    (if i=j then (2:ℝ) else 0) := by exact_mod_cast eq
  rw [lift];split <;> norm_num

theorem associate {I J K T : Type} [Fintype J] [Fintype K]
    (A : I→J→ℝ) (B : J→K→ℝ) (C : K→T→ℝ) :
    product A (product B C)=product (product A B) C := by
  funext i j;unfold product;simp only [sum_mul,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl;intro k _
  apply sum_congr rfl;intro l _;ring

theorem negative_base (e : Extension) : ∃ L : V (Fin 3)→ₗ[ℝ]V e.vertices,
    ∀ x,x≠0 → form (baseReal e) (L x) (L x)<0 := by
  cases e with
  | pendant => exact base_negative _ _ 2 (by decide) pendant_frame
  | twoStep => exact base_negative _ _ 8 (by decide) two_step_frame
  | missing => exact base_negative _ _ 8 (by decide) missing_frame

theorem actual_schur {J : Type} [Fintype J] (e : Extension) (R : e.vertices→J→ℝ) (D : M J)
    (index : IndexAtMost 3 (blockValue (baseReal e) R D)) :
    PSD (fun i j=>D i j-correction R (product (invReal e) R) i j) := by
  obtain ⟨L,neg⟩ := negative_base e
  have sy : symm (baseReal e) := fun i j=>by unfold baseReal;rw [(symmetric_table e i j).1]
  apply schur_positive 3 _ sy _ _ _ _ L neg index
  intro i j
  change product (baseReal e) (product (invReal e) R) i j=R i j
  rw [associate]
  change (∑ p, product (baseReal e) (invReal e) i p*R p j)=_
  simp [inverse_real,ite_mul]
end
end SparseHalfSuite.Schur
#print axioms SparseHalfSuite.Schur.inverse_table
#print axioms SparseHalfSuite.Schur.symmetric_table
#print axioms SparseHalfSuite.Schur.inverse_real
#print axioms SparseHalfSuite.Schur.associate
#print axioms SparseHalfSuite.Schur.negative_base
#print axioms SparseHalfSuite.Schur.actual_schur
