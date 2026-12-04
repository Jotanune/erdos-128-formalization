import Cayley_Regular
open Finset R3Spectral
namespace SparseHalfSuite.Schur
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem psd_difference {S : M ι} (sym : symm S) (ps : PSD S) {i j : ι}
    (equal : S i i+S j j=2*S i j) : ∀ k,S k i=S k j := by
  let e : V ι := fun k=>1*atom i k+(-1)*atom j k
  have entry (u v : ι) : form S (atom u) (atom v)=S u v := by
    simp [atom_row,row,atom,mul_ite]
  have en : form S e e=0 := by
    unfold e
    rw [form_add_left,form_add_right,form_add_right,entry,entry,entry,entry,sym j i]
    linarith
  have null := Regular.psd_null sym ps en
  intro k
  have eq := null k
  simp [row,e,atom,mul_add,mul_ite,Finset.sum_add_distrib] at eq
  linarith

/-- K is the correction Rᵀ B⁻¹ R. Equal contacts give equal columns of K.
The diagonal and the absence of an edge force the PSD row difference to vanish. -/
theorem equal_contacts {A K : M ι} (hs : symm A) (hk : symm K) {i j : ι}
    (di : A i i=0) (dj : A j j=0) (nonedge : A i j=0) (col : ∀ k,K k i=K k j)
    (ps : PSD (fun k l=>A k l-K k l)) : ∀ k,A k i=A k j := by
  let S : M ι := fun k l=>A k l-K k l
  have sy : symm S := fun k l=>by dsimp [S];rw [hs k l,hk k l]
  have eq : S i i+S j j=2*S i j := by
    dsimp [S];rw [di,dj,nonedge, col i,←col j,hk j i];ring
  intro k
  have h := psd_difference sy ps eq k
  dsimp [S] at h
  linarith only [h,col k]

theorem psd_two_by_two {S : M ι} (sym : symm S) (ps : PSD S) (i j : ι) :
    (S i j)^2 ≤ S i i*S j j := by
  have entry (u v : ι) : form S (atom u) (atom v)=S u v := by
    simp [atom_row,row,atom,mul_ite]
  have nonneg (a b : ℝ) : 0 ≤ a*a*S i i+2*a*b*S i j+b*b*S j j := by
    have h := ps (fun k=>a*atom i k+b*atom j k)
    rw [form_add_left,form_add_right,form_add_right,entry,entry,entry,entry,sym j i] at h
    linarith only [h]
  have di := nonneg 1 0
  by_cases z : S i i=0
  · have ne := Regular.psd_null sym ps (show form S (atom i) (atom i)=0 by rw [entry,z]) j
    have r : row S (atom i) j=S j i := by simp [row,atom,mul_ite]
    rw [r,sym j i] at ne
    rw [z,ne];norm_num
  · have dp : 0<S i i := by rcases lt_or_gt_of_ne z with h|h <;> linarith
    have p := nonneg (-(S i j)) (S i i)
    by_contra! h
    have m := mul_pos dp (sub_pos.mpr h)
    nlinarith only [p,m]

end
end SparseHalfSuite.Schur
#print axioms SparseHalfSuite.Schur.psd_difference
#print axioms SparseHalfSuite.Schur.equal_contacts
#print axioms SparseHalfSuite.Schur.psd_two_by_two
