import Main_PolicyPencil
open Finset R3Spectral
namespace SparseHalfSuite.ReplayBounds
noncomputable section
variable {I : Type} [Fintype I]

def fullMass [DecidableEq I] (w : V I) (i j : I) := if i=j then (w i)⁻¹ else 0
def fullStiffness [DecidableEq I] (A : M I) (w D : V I) (i j : I) := A i j+(if i=j then D i/w i else 0)

theorem metric_coordinate (d u : V I) (pos : ∀ i,0<d i) (cap : ∀ i,d i≤1) (k : I) : (u k)^2≤metric d u u := by
  have within : (u k)^2≤(u k)^2/d k := (le_div_iff₀ (pos k)).mpr (by simpa using mul_le_mul_of_nonneg_left (cap k) (sq_nonneg (u k)))
  have total:=single_le_sum (s:=univ) (f:=fun i=>(u i)^2/d i) (fun i _=>div_nonneg (sq_nonneg _) (pos i).le) (mem_univ k)
  exact within.trans (by simpa only [metric,pow_two] using total)

theorem tangent_coercive {n : ℕ} (d : V (Fin (n+1))) (pos : ∀ i,0<d i) (cap : ∀ i,d i≤1)
    (u : V (Fin n)) (k : Fin n) : (u k)^2≤form (massPencil d) u u := by
  have h:=metric_coordinate d (anchored u) pos cap k.castSucc
  rw [(anchored_values u).1,coordinates_metric] at h;exact h

theorem full_metric [DecidableEq I] (w u v : V I) : form (fullMass w) u v=metric w u v := by
  unfold form row fullMass metric
  apply sum_congr rfl;intro i _;simp [ite_mul,div_eq_mul_inv,mul_comm,mul_left_comm,mul_assoc]

theorem full_stiffness [DecidableEq I] (A : M I) (w D u v : V I) (pos : ∀ i,0<w i) :
    form (fullStiffness A w D) u v=metric w u (fullMode A w D v) := by
  rw [metric_fullMode _ _ _ _ _ pos,←sum_add_distrib]
  unfold form row fullStiffness image;apply sum_congr rfl;intro i _
  simp [add_mul,sum_add_distrib,ite_mul,mul_add,mul_comm,mul_left_comm,mul_assoc]

omit [Fintype I] in
theorem full_forms_symmetric [DecidableEq I] (A : M I) (sy : symm A) (w D : V I) :
    symm (fullMass w) ∧ symm (fullStiffness A w D) := by
  constructor <;> intro i j <;> by_cases eq : i=j
  all_goals first | subst j;rfl | simp [fullMass,fullStiffness,eq,Ne.symm eq,sy i j]

theorem anchored_forms_symmetric {n : ℕ} (A : M (Fin (n+1))) (sy : symm A) (d : V (Fin (n+1))) :
    symm (massPencil d) ∧ symm (stiffness A) := by
  constructor
  · intro i j;by_cases eq : i=j
    · subst j;rfl
    · simp [massPencil,eq,Ne.symm eq]
  · intro i j;unfold stiffness
    rw [sy i.castSucc j.castSucc,sy (Fin.last n) j.castSucc,sy i.castSucc (Fin.last n)];ring

end
end SparseHalfSuite.ReplayBounds
#print axioms SparseHalfSuite.ReplayBounds.metric_coordinate
#print axioms SparseHalfSuite.ReplayBounds.tangent_coercive
#print axioms SparseHalfSuite.ReplayBounds.full_metric
#print axioms SparseHalfSuite.ReplayBounds.full_stiffness
#print axioms SparseHalfSuite.ReplayBounds.full_forms_symmetric
#print axioms SparseHalfSuite.ReplayBounds.anchored_forms_symmetric

