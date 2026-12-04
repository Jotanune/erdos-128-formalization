import Main_PolicyProgramMode
import Main_PolicyProgramTrial
open SpectralReplay Finset R3Spectral
namespace SparseHalfSuite.ReplayBounds
noncomputable section

/-- On a tangent face the same recorded pivot matrix, residual and integer radius
enclose the lifted mode, including the eliminated last coordinate. -/
theorem tangent_program_mode {n : ℕ} (A : Mat) (w D d trial : Vec) (H : M (Fin (n+1)))
    (a : V (Fin (n+1))) (x : V (Fin n)) (sy : symm H) (diag : H (Fin.last n) (Fin.last n)=0)
    (rows : MatTruth A H) (dd : VecTruth d a) (tx : VecTruth trial (anchored x))
    (lo : ∀ i : Fin (n+1),0<(SpectralReplay.get d i.val).lo)
    (cap : ∀ i : Fin (n+1),(SpectralReplay.get d i.val).hi≤unitScale)
    (α t : ℤ) (gap : t<α) (ok : oneNegative (activePencil A w D d (n+1) n false α)=true)
    (sq : let N:=residualBill (activeResidual A D d trial t false (n+1)) d (n+1)
          N≤rootBound N 0 1024 11*rootBound N 0 1024 11)
    (point : ∀ i : Fin (n+1),(SpectralReplay.get trial i.val).lo=(SpectralReplay.get trial i.val).hi)
    (pass : ∃ i : Fin (n+1),integerRadius (residualBill (activeResidual A D d trial t false (n+1)) d (n+1)) α t<(SpectralReplay.get trial i.val).mag) :
    ∃ (e : V (Fin n)) (lam b : ℝ),form (massPencil a) e e=1 ∧ lam<(α:ℝ)/scale ∧
      (∀ i,row (stiffness H) e i=lam*row (massPencil a) e i) ∧ (fun i=>b*anchored e i)≠0 ∧
      VecTruth (trial.map fun c=>widen c (integerRadius (residualBill (activeResidual A D d trial t false (n+1)) d (n+1)) α t)) (fun i=>b*anchored e i) := by
  have limits i:=mobility_bounds (dd.2 i) (lo i) (cap i)
  have matrix:=tangent_pencil_data A w D d H a rows dd lo α
  have non : (sumV d).avoidZero=true := by
    apply sum_avoids_zero (by rw [dd.1];omega)
    intro k;exact lo ⟨k.val,dd.1 ▸ k.isLt⟩
  have F:=tangent_residual_data A D d trial H a (anchored x) rows dd tx t non
  have sep : (t:ℝ)/scale<(α:ℝ)/scale := (div_lt_div_iff_of_pos_right scale_pos).mpr (by exact_mod_cast gap)
  obtain ⟨e,lam,b,norm,low,eig,dist⟩:=tangent_projection _ H sy diag a x (fun i=>(limits i).1) (fun i=>(limits i).2) _ _ sep matrix.1 matrix.2 ok
  have close:=rounded_radius d _ a _ α t lo dd F gap sq
  refine ⟨e,lam,b,norm,low,eig,nonzero_padded_mode trial (anchored x) _ tx _ point pass (fun i=>(dist i).trans close),?_⟩
  exact enclose_mode trial d _ (anchored x) _ a _ α t lo dd F tx gap sq dist
end
end SparseHalfSuite.ReplayBounds
#print axioms SparseHalfSuite.ReplayBounds.tangent_program_mode

