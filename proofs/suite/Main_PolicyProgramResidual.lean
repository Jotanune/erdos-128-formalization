import Main_PolicyProgramData
open SpectralReplay Finset R3Spectral
namespace SparseHalfSuite.ReplayBounds
noncomputable section

theorem full_residual_data {n : ℕ} (A : Mat) (D d v : Vec) (H : M (Fin n)) (deg μ x : V (Fin n))
    (rows : MatTruth A H) (dd : VecTruth d μ) (degrees : VecTruth D deg)
    (trial : VecTruth v x) (t : ℤ) :
    VecTruth (activeResidual A D d v t true n) (residual (fullMode H μ deg x) x ((t:ℝ)/scale)) := by
  have act:=applied_truth A H v x rows trial
  have zero : Encloses z 0 := by simpa [z] using whole 0
  refine ⟨by simp [activeResidual,makeV],?_⟩
  intro i;unfold activeResidual;rw [make_coord _ _ _ i.isLt]
  have c:=difference (act.2 i) zero
  rw [sub_zero] at c
  exact difference (sum (product (dd.2 i) c) (product (degrees.2 i) (trial.2 i))) (product (raw t) (trial.2 i))

theorem tangent_residual_data {n : ℕ} (A : Mat) (D d v : Vec) (H : M (Fin n)) (μ x : V (Fin n))
    (rows : MatTruth A H) (dd : VecTruth d μ) (trial : VecTruth v x) (t : ℤ)
    (non : (sumV d).avoidZero=true) :
    VecTruth (activeResidual A D d v t false n) (residual (constrained H μ x) x ((t:ℝ)/scale)) := by
  have act:=applied_truth A H v x rows trial
  have centre:=quotient (vec_dot d (applied A v) μ (image H x) dd act) (vec_sum d μ dd) non
  have zero : Encloses z 0 := by simpa [z] using whole 0
  refine ⟨by simp [activeResidual,makeV],?_⟩
  intro i;unfold activeResidual;rw [make_coord _ _ _ i.isLt]
  have h:=sum (product (dd.2 i) (difference (act.2 i) centre)) zero
  rw [add_zero] at h
  exact difference h (product (raw t) (trial.2 i))

theorem final_centre_data {n : ℕ} (w v : Vec) (a x : V (Fin n)) (wa : VecTruth w a)
    (vx : VecTruth v x) (non : (sumV w).avoidZero=true) :
    VecTruth (finalCentre w v n) (fun i=>x i-a i*((∑ j,x j)/(∑ j,a j))) := by
  have c:=quotient (vec_sum v x vx) (vec_sum w a wa) non
  refine ⟨by simp [finalCentre,makeV],?_⟩
  intro i;unfold finalCentre;rw [make_coord _ _ _ i.isLt]
  exact difference (vx.2 i) (product (wa.2 i) c)
end
end SparseHalfSuite.ReplayBounds
#print axioms SparseHalfSuite.ReplayBounds.full_residual_data
#print axioms SparseHalfSuite.ReplayBounds.tangent_residual_data
#print axioms SparseHalfSuite.ReplayBounds.final_centre_data

