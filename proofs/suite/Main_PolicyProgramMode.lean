import Main_PolicyProgramPencil
import Main_PolicyProgramResidual
open SpectralReplay Finset R3Spectral
namespace SparseHalfSuite.ReplayBounds
noncomputable section

/-- This repackaging keeps the dimension of a read matrix independent of the
expression used to compute its array size. -/
theorem full_projection {n : ℕ} (C : Mat) (H : M (Fin n)) (sy : symm H)
    (a D x : V (Fin n)) (pos : ∀ i,0<a i) (cap : ∀ i,a i≤1) (α t : ℝ) (gap : t<α)
    (sq : Square C n) (data : ∀ i j : Fin n,Encloses (atM C i.val j.val)
       (pencil (fullStiffness H a D) (fullMass a) α i j)) (ok : oneNegative C=true) :
    ∃ (v : V (Fin n)) (ev b : ℝ),form (fullMass a) v v=1 ∧ ev<α ∧
      (∀ i,row (fullStiffness H a D) v i=ev*row (fullMass a) v i) ∧
      ∀ i,|x i-b*v i|≤Real.sqrt (metric a (residual (fullMode H a D x) x t) (residual (fullMode H a D x) x t))/(α-t) := by
  obtain ⟨eq,rows⟩:=sq
  subst n
  exact full_mode_enclosure C H sy a D x pos cap α t _ gap ⟨rfl,rows⟩ data ok le_rfl

theorem tangent_projection {n : ℕ} (C : Mat) (H : M (Fin (n+1))) (sy : symm H)
    (diag : H (Fin.last n) (Fin.last n)=0) (a : V (Fin (n+1))) (x : V (Fin n))
    (pos : ∀ i,0<a i) (cap : ∀ i,a i≤1) (α t : ℝ) (gap : t<α) (sq : Square C n)
    (data : ∀ i j : Fin n,Encloses (atM C i.val j.val) (pencil (stiffness H) (massPencil a) α i j))
    (ok : oneNegative C=true) :
    ∃ (v : V (Fin n)) (ev b : ℝ),form (massPencil a) v v=1 ∧ ev<α ∧
      (∀ i,row (stiffness H) v i=ev*row (massPencil a) v i) ∧
      (let F:=residual (constrained H a (anchored x)) (anchored x) t
       ∀ i,|anchored x i-b*anchored v i|≤Real.sqrt (metric a F F)/(α-t)) := by
  obtain ⟨eq,rows⟩:=sq
  subst n
  exact tangent_mode_enclosure C H sy diag a x pos cap α t _ gap ⟨rfl,rows⟩ data ok le_rfl

/-- All interval matrices and the residual in this statement are the arrays constructed
by the replay program. A passing inertia and radius check encloses an actual nonzero
multiple of a physical generalized eigenmode. -/
theorem full_program_mode {n : ℕ} (A : Mat) (w D trial : Vec) (H : M (Fin n)) (a v x : V (Fin n))
    (sy : symm H) (rows : MatTruth A H) (wa : VecTruth w a) (dv : VecTruth D v) (tx : VecTruth trial x)
    (lo : ∀ i : Fin n,0<(SpectralReplay.get w i.val).lo) (cap : ∀ i : Fin n,(SpectralReplay.get w i.val).hi≤unitScale)
    (α t : ℤ) (gap : t<α) (ok : oneNegative (activePencil A w D w n n true α)=true)
    (sq : let N:=residualBill (activeResidual A D w trial t true n) w n;N≤rootBound N 0 1024 11*rootBound N 0 1024 11)
    (point : ∀ i : Fin n,(SpectralReplay.get trial i.val).lo=(SpectralReplay.get trial i.val).hi)
    (pass : ∃ i : Fin n,integerRadius (residualBill (activeResidual A D w trial t true n) w n) α t<(SpectralReplay.get trial i.val).mag) :
    ∃ (e : V (Fin n)) (lam b : ℝ),form (fullMass a) e e=1 ∧ lam<(α:ℝ)/scale ∧
      (∀ i,row (fullStiffness H a v) e i=lam*row (fullMass a) e i) ∧ (fun i=>b*e i)≠0 ∧
      VecTruth (trial.map fun c=>widen c (integerRadius (residualBill (activeResidual A D w trial t true n) w n) α t)) (fun i=>b*e i) := by
  have limits i:=mobility_bounds (wa.2 i) (lo i) (cap i)
  have matrix:=full_pencil_data A w D H a v rows wa dv lo α
  have F:=full_residual_data A D w trial H v a x rows wa dv tx t
  have sep : (t:ℝ)/scale<(α:ℝ)/scale := (div_lt_div_iff_of_pos_right scale_pos).mpr (by exact_mod_cast gap)
  obtain ⟨e,lam,b,norm,low,eig,dist⟩:=full_projection _ H sy a v x (fun i=>(limits i).1) (fun i=>(limits i).2) _ _ sep matrix.1 matrix.2 ok
  have close:=rounded_radius w _ a _ α t lo wa F gap sq
  refine ⟨e,lam,b,norm,low,eig,nonzero_padded_mode trial x _ tx _ point pass (fun i=>(dist i).trans close),?_⟩
  exact enclose_mode trial w _ x _ a _ α t lo wa F tx gap sq dist
end
end SparseHalfSuite.ReplayBounds
#print axioms SparseHalfSuite.ReplayBounds.full_projection
#print axioms SparseHalfSuite.ReplayBounds.tangent_projection
#print axioms SparseHalfSuite.ReplayBounds.full_program_mode

