import Main_PolicyProgram
open SpectralReplay Finset R3Spectral
namespace SparseHalfSuite.ReplayBounds
noncomputable section

def MatTruth {n : ℕ} (a : Mat) (H : M (Fin n)) := a.size=n ∧ ∀ i : Fin n,VecTruth (a[i.val]?.getD #[]) (H i)

theorem made_matrix (n : ℕ) (f : ℕ→ℕ→Box) : Square (makeM n f) n := by
  constructor
  · simp [makeM]
  · intro i hi;simp [RowAt,makeM,makeV,hi]

theorem matrix_entry (n i j : ℕ) (f : ℕ→ℕ→Box) (hi : i<n) (hj : j<n) :
    atM (makeM n f) i j=f i j := by simp [makeM,makeV,atM,SpectralReplay.get,hi,hj]

theorem active_truth (g : Graph) (U : Array ℕ) :
    MatTruth (activeMatrix g U) (fun i j : Fin U.size=>if g.adj U[i.val]! U[j.val]! then 1 else 0) := by
  refine ⟨by simp [activeMatrix,makeM],?_⟩
  intro i
  constructor
  · simp [activeMatrix,makeM,makeV,i.isLt]
  · intro j
    change Encloses (atM (activeMatrix g U) i.val j.val) _
    unfold activeMatrix;rw [matrix_entry _ _ _ _ i.isLt j.isLt]
    by_cases edge : g.adj U[i.val]! U[j.val]!
    · simpa only [edge,if_true,one,Int.cast_one] using whole 1
    · simpa only [edge,if_false,z,Int.cast_zero] using whole 0

theorem applied_truth {n : ℕ} (A : Mat) (H : M (Fin n)) (v : Vec) (x : V (Fin n))
    (rows : MatTruth A H) (vx : VecTruth v x) : VecTruth (applied A v) (image H x) := by
  refine ⟨by simp [applied,rows.1],?_⟩
  intro i
  have avail : i.val<A.size := rows.1.symm ▸ i.isLt
  have bill:=vec_dot (A[i.val]?.getD #[]) v (H i) x (rows.2 i) vx
  simpa [SpectralReplay.get,applied,avail,image] using bill

theorem mapped_entry {J : Type} (a : Array J) (f : J→Box) (i : ℕ) (h : i<a.size) :
    SpectralReplay.get (a.map f) i=f a[i] := by
  rw [SpectralReplay.get,getElem?_pos _ _ (by simpa using h)]
  simp

def realWeights (g : Graph) (U : Array ℕ) (i : Fin U.size) : ℝ :=
  (g.units[U[i.val]!]! : ℝ)/(g.units.toList.sum:ℝ)

theorem weights_truth (g : Graph) (U : Array ℕ) (valid : ∀ i : Fin U.size,U[i.val]!<g.units.size)
    (non : g.units.toList.sum≠0) : VecTruth (localWeights g U) (realWeights g U) := by
  refine ⟨by simp [localWeights],?_⟩;intro i
  have hi:=valid i
  have hi' : U[i.val]<g.units.size := by simpa only [getElem!_pos U i.val i.isLt] using hi
  rw [localWeights,mapped_entry _ _ _ i.isLt,Graph.W,mapped_entry _ _ _ hi']
  unfold realWeights;rw [getElem!_pos U i.val i.isLt,getElem!_pos g.units _ hi']
  have nz : (g.units.toList.sum:ℤ)≠0 := by exact_mod_cast non
  have val:=ratio (g.units[U[i.val]]:ℤ) (g.units.toList.sum:ℤ) nz
  simpa only [Int.cast_natCast] using val

def mobilityLaw {n : ℕ} (m : ℕ) (x w D : V (Fin n)) (j : Fin n) :=
  if m==2 then x j*(w j-x j) else if m==3 then w j*max (1/(10^10)) (D j) else w j

theorem mobility_truth (U : Array ℕ) (f w D : Vec) (x a degree : V (Fin U.size)) (m : ℕ)
    (fx : ∀ i : Fin U.size,Encloses (SpectralReplay.get f U[i.val]!) (x i))
    (wa : VecTruth w a) (degrees : VecTruth D degree) :
    VecTruth (activeMobility U f w D m) (mobilityLaw m x a degree) := by
  refine ⟨by simp [activeMobility,makeV],?_⟩
  intro i;unfold activeMobility;rw [make_coord _ _ _ i.isLt]
  unfold mobilityLaw
  by_cases a2 : m==2
  · simp only [a2,if_true];exact product (fx i) (difference (wa.2 i) (fx i))
  · simp only [a2,if_false,Bool.false_eq_true]
    by_cases a3 : m==3
    · simp only [a3,if_true]
      have eps : Encloses (Box.ratio 1 (10^10)) (1/(10^10)) := by convert ratio 1 (10^10) (by norm_num) using 1;norm_num
      exact product (wa.2 i) (max_box eps (degrees.2 i))
    · simpa only [a3,if_false,Bool.false_eq_true] using wa.2 i
end
end SparseHalfSuite.ReplayBounds
#print axioms SparseHalfSuite.ReplayBounds.made_matrix
#print axioms SparseHalfSuite.ReplayBounds.matrix_entry
#print axioms SparseHalfSuite.ReplayBounds.active_truth
#print axioms SparseHalfSuite.ReplayBounds.applied_truth
#print axioms SparseHalfSuite.ReplayBounds.mapped_entry
#print axioms SparseHalfSuite.ReplayBounds.weights_truth
#print axioms SparseHalfSuite.ReplayBounds.mobility_truth

