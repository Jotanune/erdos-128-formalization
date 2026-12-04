import Main_PolicyProgramData
open SpectralReplay Finset R3Spectral
namespace SparseHalfSuite.ReplayBounds
noncomputable section

theorem inverse_at (a : Vec) (i : ℕ) (h : i<a.size) :
    SpectralReplay.get (a.map Box.inv) i=(SpectralReplay.get a i).inv := by
  rw [mapped_entry _ _ _ h];simp [SpectralReplay.get,h]

theorem full_pencil_data {n : ℕ} (A : Mat) (w D : Vec) (H : M (Fin n)) (a v : V (Fin n))
    (rows : MatTruth A H) (wa : VecTruth w a) (dv : VecTruth D v)
    (pos : ∀ i : Fin n,0<(SpectralReplay.get w i.val).lo) (α : ℤ) :
    Square (activePencil A w D w n n true α) n ∧
    ∀ i j : Fin n,Encloses (atM (activePencil A w D w n n true α) i.val j.val)
      (pencil (fullStiffness H a v) (fullMass a) ((α:ℝ)/scale) i j) := by
  refine ⟨made_matrix _ _,?_⟩
  intro i j
  have iv : i.val<w.size := wa.1.symm ▸ i.isLt
  have cell : Encloses (atM A i.val j.val) (H i j) := (rows.2 i).2 j
  have entry:=full_entry H a v i j _ _ _ α cell (wa.2 i) (dv.2 i) (pos i)
  unfold activePencil
  simp only [matrix_entry _ _ _ _ i.isLt j.isLt,Bool.true_eq,if_true,inverse_at w _ iv,beq_iff_eq]
  simpa only [Fin.ext_iff] using entry

theorem tangent_pencil_data {n : ℕ} (A : Mat) (w D d : Vec) (H : M (Fin (n+1))) (μ : V (Fin (n+1)))
    (rows : MatTruth A H) (dd : VecTruth d μ)
    (pos : ∀ i : Fin (n+1),0<(SpectralReplay.get d i.val).lo) (α : ℤ) :
    Square (activePencil A w D d (n+1) n false α) n ∧
    ∀ i j : Fin n,Encloses (atM (activePencil A w D d (n+1) n false α) i.val j.val)
      (pencil (stiffness H) (massPencil μ) ((α:ℝ)/scale) i j) := by
  refine ⟨made_matrix _ _,?_⟩
  intro i j
  let k:=Fin.last n
  have iv : i.val<d.size := dd.1.symm ▸ i.castSucc.isLt
  have kv : n<d.size := dd.1.symm ▸ (Nat.lt_succ_self n)
  have read (u t : Fin (n+1)) : Encloses (atM A u.val t.val) (H u t) := (rows.2 u).2 t
  have entry:=tangent_entry H μ i j _ _ _ _ _ α (read i.castSucc j.castSucc) (read k j.castSucc)
    (read i.castSucc k) (dd.2 i.castSucc) (dd.2 k) (pos i.castSucc) (pos k)
  unfold activePencil
  simp only [matrix_entry _ _ _ _ i.isLt j.isLt,Bool.false_eq_true,if_false,Nat.add_sub_cancel,
    inverse_at d _ iv,inverse_at d _ kv,beq_iff_eq]
  simpa only [Fin.ext_iff,k,Fin.val_last] using entry
end
end SparseHalfSuite.ReplayBounds
#print axioms SparseHalfSuite.ReplayBounds.inverse_at
#print axioms SparseHalfSuite.ReplayBounds.full_pencil_data
#print axioms SparseHalfSuite.ReplayBounds.tangent_pencil_data

