import Rigidity_SupportRestriction
open Finset R3Spectral
namespace SparseHalfSuite.ChvatalModel.Supports
noncomputable section

/-- An integer regulator can vanish on the extra patterns. Only its
positive rows are forced to be tight. -/
theorem regulator_core_rows {n : ℕ} (E : Fin n→Fin n→Bool) (z : Fin n→ℕ)
    (sym : ∀ i j,E i j=E j i) (flat : ∀ i,3*loadRow E z i=∑ j,z j)
    (w : V (Fin n)) (law : capacities w) (low : ∀ i,1/3≤row (massMatrix E) w i) :
    ∀ i,0<z i → row (massMatrix E) w i=1/3 := by
  let A:=massMatrix E
  let u (i : Fin n):=(z i:ℝ)
  let d:=(∑ j,z j:ℕ)
  have size : (∑ i,u i)=(d:ℝ) := by simp [u,d]
  have val (i : Fin n) : row A u i=(d:ℝ)/3 := by
    have eq:3*(loadRow E z i:ℝ)=(d:ℝ) := by exact_mod_cast flat i
    rw [load_cast] at eq;change 3*row A u i=_ at eq;linarith
  have symmetry : R3Spectral.symm A := fun i j=>by dsimp [A,massMatrix];rw [sym i j]
  have sw:=form_symm symmetry u w
  change (∑ i,u i*row A w i)=∑ j,w j*row A u j at sw
  simp_rw [val] at sw;rw [←sum_mul,law.2,one_mul] at sw
  have sum : (∑ i,u i*(row A w i-1/3))=0 := by
    simp_rw [mul_sub];rw [sum_sub_distrib,sw,←sum_mul,size];ring
  have zero:=(sum_eq_zero_iff_of_nonneg (fun i (_ : i∈univ)=>mul_nonneg (Nat.cast_nonneg (z i)) (sub_nonneg.mpr (low i)))).mp sum
  intro i hi
  have positive : 0<u i:=by change (0:ℝ)<(z i:ℝ);exact_mod_cast hi
  exact sub_eq_zero.mp ((mul_eq_zero.mp (zero i (mem_univ i))).resolve_left positive.ne')

end
end SparseHalfSuite.ChvatalModel.Supports
#print axioms SparseHalfSuite.ChvatalModel.Supports.regulator_core_rows
