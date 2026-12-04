import Rigidity_ChvatalFrame
open Finset R3Spectral
namespace SparseHalfSuite.ChvatalModel
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]

def loadRow (E : I→I→Bool) (z : I→ℕ) (i : I) := ∑ j,if E i j then z j else 0
def massMatrix (E : I→I→Bool) (i j : I) : ℝ := if E i j then 1 else 0

def StrictDeficit (E : I→I→Bool) (S : Finset I) (z : I→ℕ) : Prop :=
  (∀ i,i∉S → z i=0) ∧ (∀ i∈S,3*loadRow E z i≤∑ j,z j) ∧ ∃ i∈S,3*loadRow E z i<∑ j,z j
def StrictFeasible (E : I→I→Bool) (S : Finset I) (z : I→ℕ) : Prop :=
  (0<∑ j,z j) ∧ (∀ i,i∈S ↔ 0<z i) ∧ ∀ i∈S,(∑ j,z j)≤3*loadRow E z i

instance (E : I→I→Bool) (S : Finset I) (z : I→ℕ) : Decidable (StrictDeficit E S z) := by
  unfold StrictDeficit;infer_instance
instance (E : I→I→Bool) (S : Finset I) (z : I→ℕ) : Decidable (StrictFeasible E S z) := by
  unfold StrictFeasible;infer_instance

omit [DecidableEq I] in theorem load_cast (E : I→I→Bool) (z : I→ℕ) (i : I) :
    (loadRow E z i:ℝ)=row (massMatrix E) (fun j=>(z j:ℝ)) i := by
  unfold loadRow row;push_cast;apply Finset.sum_congr rfl;intro j _
  cases h : E i j <;> simp [massMatrix,h]

theorem strict_deficit_excludes (E : I→I→Bool) (sy : ∀ i j,E i j=E j i) (S : Finset I)
    (z : I→ℕ) (cert : StrictDeficit E S z) (w : V I) (law : capacities w) (support : ∀ i,i∈S ↔ 0<w i)
    (low : ∀ i∈S,1/3≤row (massMatrix E) w i) : False := by
  let A:=massMatrix E
  let u (i : I):=(z i:ℝ)
  let d:=(∑ j,z j : ℕ)
  have fcast : (∑ j,u j)=(d:ℝ) := by simp [u,d]
  have weights i : 0≤u i := Nat.cast_nonneg _
  have cs (i : I) (h : i∈S) : 3*row A u i≤d := by
    rw [←load_cast];exact_mod_cast cert.2.1 i h
  have above i : u i*(1/3)≤u i*row A w i := by
    by_cases h : i∈S
    · exact mul_le_mul_of_nonneg_left (low i h) (weights i)
    · have eq : u i=0 := by simp [u,cert.1 i h]
      simp [eq]
  have below i : w i*row A u i≤w i*((d:ℝ)/3) := by
    by_cases h : i∈S
    · exact mul_le_mul_of_nonneg_left (by linarith only [cs i h]) (law.1 i)
    · have eq:=le_antisymm (le_of_not_gt (fun pos=>h ((support i).mpr pos))) (law.1 i)
      simp [eq]
  obtain ⟨i,hi,strict⟩:=cert.2.2
  have small : 3*row A u i<(d:ℝ) := by rw [←load_cast];exact_mod_cast strict
  have lt : w i*row A u i<w i*((d:ℝ)/3) := mul_lt_mul_of_pos_left (by linarith only [small]) ((support i).mp hi)
  have lower:=Finset.sum_le_sum (s:=univ) (fun j _=>above j)
  have upper:=Finset.sum_lt_sum (s:=univ) (fun j _=>below j) ⟨i,mem_univ i,lt⟩
  rw [←sum_mul,fcast] at lower;rw [←sum_mul,law.2,one_mul] at upper
  have symmetric : symm A := fun i j=>by dsimp [A,massMatrix];rw [sy i j]
  have swap:=form_symm symmetric w u
  change (∑ i,w i*row A u i)=∑ i,u i*row A w i at swap
  linarith only [lower,upper,swap]

omit [DecidableEq I] in theorem positive_primal_realizes (E : I→I→Bool) (S : Finset I) (z : I→ℕ) (cert : StrictFeasible E S z) :
    ∃ w : V I,capacities w ∧ (∀ i,i∈S ↔ 0<w i) ∧ ∀ i∈S,1/3≤row (massMatrix E) w i := by
  let d:=(∑ j,z j:ℕ)
  have dp : 0<(d:ℝ) := by exact_mod_cast cert.1
  let w (i : I):=(z i:ℝ)/d
  have law : capacities w := ⟨fun i=>div_nonneg (Nat.cast_nonneg _) dp.le,by
    simp [w,div_eq_mul_inv,←sum_mul,←Nat.cast_sum,d,dp.ne']⟩
  refine ⟨w,law,fun i=>?_,?_⟩
  · simpa only [w,div_pos_iff_of_pos_right dp,Nat.cast_pos] using cert.2.1 i
  · intro i hi
    have normalize : row (massMatrix E) w i=(loadRow E z i:ℝ)/d := by
      rw [load_cast];simp [row,w,div_eq_mul_inv,←mul_assoc,←sum_mul]
    rw [normalize,le_div_iff₀ dp]
    have h : (d:ℝ)≤3*(loadRow E z i:ℝ) := by exact_mod_cast cert.2.2 i hi
    linarith
end
end SparseHalfSuite.ChvatalModel
#print axioms SparseHalfSuite.ChvatalModel.load_cast
#print axioms SparseHalfSuite.ChvatalModel.strict_deficit_excludes
#print axioms SparseHalfSuite.ChvatalModel.positive_primal_realizes
