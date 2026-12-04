import Main_PolicyResidualGap
open Finset R3Spectral
namespace SparseHalfSuite.ReplayBounds
noncomputable section

def paddedEntry {n : ℕ} (H : M (Fin n)) (i j : ℕ) :=
  if hi : i<n then if hj : j<n then H ⟨i,hi⟩ ⟨j,hj⟩ else 0 else 0

theorem form_square {I : Type} [Fintype I] (A : M I) (v : V I) : squareForm A v=form A v v := by
  unfold squareForm form row;simp only [mul_sum,mul_assoc]

/-- A successful interval inertia test on the physical stiffness-minus-mass matrix
selects a real generalized eigenmode with a lower bound on its entire complement. -/
theorem machine_mode (boxes : SpectralReplay.Mat) (A B : M (Fin boxes.size))
    (sa : symm A) (sb : symm B) (coercive : ∀ x : V (Fin boxes.size),∀ i,(x i)^2≤form B x x) (α : ℝ)
    (square : Square boxes boxes.size)
    (encl : ∀ i j : Fin boxes.size,Encloses (SpectralReplay.atM boxes i.val j.val) (pencil A B α i j))
    (checked : SpectralReplay.oneNegative boxes=true) :
    ∃ (v : V (Fin boxes.size)) (ev : ℝ),form B v v=1 ∧ ev<α ∧ (∀ i,row A v i=ev*row B v i) ∧
      ∀ x : V (Fin boxes.size),form B x v=0 → α*form B x x≤form A x x := by
  let H:=pencil A B α
  have sy : ∀ i j,paddedEntry H i j=paddedEntry H j i := by
    intro i j;by_cases hi : i<boxes.size <;> by_cases hj : j<boxes.size
    · simp [paddedEntry,hi,hj,H,pencil,sa ⟨i,hi⟩ ⟨j,hj⟩,sb ⟨i,hi⟩ ⟨j,hj⟩]
    all_goals simp [paddedEntry,hi,hj]
  have data i (hi : i<boxes.size) j (hj : j<boxes.size) :
      Encloses (SpectralReplay.atM boxes i j) (paddedEntry H i j) := by
    simpa only [paddedEntry,dif_pos hi,dif_pos hj,H] using encl ⟨i,hi⟩ ⟨j,hj⟩
  have eq : localMatrix boxes.size 0 (paddedEntry H)=H := by
    funext i j;simp [localMatrix,paddedEntry,i.isLt,j.isLt]
  obtain ⟨l,neg,kernel⟩:=one_negative_inertia boxes _ sy square data checked
  rw [eq] at neg kernel
  simp only [form_square] at neg kernel
  exact select_mode A B sa sb coercive α l neg kernel

end
end SparseHalfSuite.ReplayBounds
#print axioms SparseHalfSuite.ReplayBounds.form_square
#print axioms SparseHalfSuite.ReplayBounds.machine_mode

