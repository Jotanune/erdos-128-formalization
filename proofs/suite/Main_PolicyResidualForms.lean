import Main_PolicyPhysicalForms
open Finset R3Spectral
namespace SparseHalfSuite.ReplayBounds
noncomputable section
variable {I : Type} [Fintype I]

def residual (rhs x : V I) (t : ℝ) (i : I) := rhs i-t*x i

theorem metric_residual (d y h v : V I) (t : ℝ) :
    metric d y (residual h v t)=metric d y h-t*metric d y v := by
  unfold metric residual;rw [mul_sum,←sum_sub_distrib]
  apply sum_congr rfl;intro i _;ring

theorem full_residual [DecidableEq I] (A : M I) (w D x y : V I) (t : ℝ) (pos : ∀ i,0<w i) :
    form (fullMass w) y (residual (fullMode A w D x) x t)=
      form (fullStiffness A w D) y x-t*form (fullMass w) y x := by
  rw [full_metric,full_metric,full_stiffness _ _ _ _ _ pos,metric_residual]

theorem tangent_residual {n : ℕ} (A : M (Fin (n+1))) (d : V (Fin (n+1))) (t : ℝ)
    (diag : A (Fin.last n) (Fin.last n)=0) (pos : ∀ i,0<d i) (x : V (Fin n)) :
    let F:=residual (constrained A d (anchored x)) (anchored x) t
    let u:=fun j : Fin n=>F j.castSucc
    anchored u=F ∧ form (massPencil d) u u=metric d F F ∧
      ∀ y,form (massPencil d) y u=form (stiffness A) y x-t*form (massPencil d) y x := by
  intro F u
  have total : (∑ i,d i)≠0 := (sum_pos' (fun i _=>(pos i).le) ⟨Fin.last n,mem_univ _,pos _⟩).ne'
  have tangent : (∑ i,F i)=0 := by
    simp only [F,residual,sum_sub_distrib,←mul_sum,constrained_tangent A d _ total,anchored_zero,mul_zero,sub_zero]
  have lift : anchored u=F := anchored_spans F tangent
  have mass (y z : V (Fin n)) : form (massPencil d) y z=metric d (anchored y) (anchored z) := (coordinates_metric d y z).symm
  have bill (y : V (Fin n)) : form (stiffness A) y x=metric d (anchored y) (constrained A d (anchored x)) := by
    rw [metric_constrained _ _ _ _ pos (anchored_zero y),coordinates_stiffness _ diag];rfl
  refine ⟨lift,by rw [mass,lift],?_⟩
  intro y;rw [mass,mass,bill,lift];exact metric_residual _ _ _ _ _
end
end SparseHalfSuite.ReplayBounds
#print axioms SparseHalfSuite.ReplayBounds.metric_residual
#print axioms SparseHalfSuite.ReplayBounds.full_residual
#print axioms SparseHalfSuite.ReplayBounds.tangent_residual

