import Main_PivotInertia
open Finset R3Spectral
namespace SparseHalfSuite.ReplayBounds
noncomputable section

/-- An orthonormal generalized eigenbasis diagonalizes the shifted form with
entries equal to the eigenvalues minus the separator.  Its unique entry below
the separator can therefore be identified from the certified real inertia. -/
theorem unique_below {I J : Type} [Fintype I] [DecidableEq I] (Q : V J→ℝ) (l : V J→ₗ[ℝ]ℝ)
    (witness : ∃ x,Q x<0) (kernel : ∀ x,l x=0 → x≠0 → 0<Q x)
    (e : V I≃ₗ[ℝ]V J) (eigen : V I) (α : ℝ)
    (diagonal : ∀ x,Q (e x)=∑ i,(eigen i-α)*(x i)^2) :
    ∃! k,eigen k<α := by
  obtain ⟨v,neg⟩ := witness
  obtain ⟨i,hi⟩ : ∃ i,eigen i<α := by
    by_contra! h
    have non := sum_nonneg (s:=univ) (fun j _=>mul_nonneg (sub_nonneg.mpr (h j)) (sq_nonneg ((e.symm v) j)))
    rw [←diagonal,e.apply_symm_apply] at non;exact (not_lt_of_ge non) neg
  let atom (i : I) (j : I) : ℝ := if j=i then 1 else 0
  let c i := l (e (atom i))
  have distinct (i j : I) (a : eigen i<α) (b : eigen j<α) (diff : i≠j) : False := by
    have flag (k : I) (lt : eigen k<α) : c k≠0 := by
      intro hk
      have neq : atom k≠0 := by intro z;have h := congrFun z k;simp [atom] at h
      have pos := kernel (e (atom k)) hk (fun eq=>neq (e.injective (eq.trans e.map_zero.symm)))
      rw [diagonal] at pos
      have row t : (eigen t-α)*(atom k t)^2=if t=k then eigen k-α else 0 := by by_cases h : t=k <;> simp [h,atom]
      simp_rw [row] at pos;simp at pos;linarith
    let x := c j • atom i-c i • atom j
    have xat : x i=c j := by simp [x,atom,diff]
    have xne : x≠0 := by intro z;have h := congrFun z i;rw [xat] at h;exact flag j b h
    have lx : l (e x)=0 := by dsimp [x,c];simp [mul_comm]
    have pos := kernel (e x) lx (fun h=>xne (e.injective (h.trans e.map_zero.symm)))
    rw [diagonal] at pos
    have non (k : I) : (eigen k-α)*(x k)^2≤0 := by
      by_cases h : k=i
      · subst k;exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr a.le) (sq_nonneg _)
      · by_cases s : k=j
        · subst k;exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr b.le) (sq_nonneg _)
        · simp [x,atom,h,s]
    exact (not_lt_of_ge (sum_nonpos (s:=univ) (fun k _=>non k))) pos
  exact ⟨i,hi,fun j h=>by by_contra neq;exact distinct j i h hi neq⟩

/-- In eigen-coordinates, a residual bounds the component orthogonal to the one
eigenmode below the separator.  This uses the spectral gap to the trial value. -/
theorem complement_norm {I : Type} [Fintype I] [DecidableEq I] (ev a : V I) (k : I)
    {α trial S : ℝ} (gap : trial<α) (separator : ∀ j,j≠k → α≤ev j)
    (res : (∑ j,((ev j-trial)*a j)^2)≤S) :
    (∑ j,if j=k then 0 else (a j)^2)*(α-trial)^2≤S := by
  rw [sum_mul]
  refine (sum_le_sum (fun j _=>?_)).trans res
  by_cases eq : j=k
  · simp only [eq,if_true,zero_mul];exact sq_nonneg _
  · rw [if_neg eq,mul_pow,mul_comm]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (sub_nonneg.mpr gap.le) (sub_le_sub_right (separator j eq) _) 2) (sq_nonneg _)
end
end SparseHalfSuite.ReplayBounds
#print axioms SparseHalfSuite.ReplayBounds.unique_below
#print axioms SparseHalfSuite.ReplayBounds.complement_norm

