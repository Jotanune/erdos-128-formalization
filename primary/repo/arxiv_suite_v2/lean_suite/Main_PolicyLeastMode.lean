import Main_PolicyProgramMode
open Finset R3Spectral
namespace SparseHalfSuite.ReplayBounds
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]

theorem same_low_value (A B : M I) (sa : symm A) (sb : symm B) (v e : V I) {t lam α : ℝ}
    (unit : form B e e=1) (ev : ∀ i,row A v i=t*row B v i) (ee : ∀ i,row A e i=lam*row B e i)
    (low : lam<α) (apart : ∀ y,form B y v=0 → α*form B y y≤form A y y) : lam=t := by
  by_contra ne
  have a:=eigen_pairing A B v ev e
  have b:=eigen_pairing A B e ee v
  rw [form_symm sa v e,form_symm sb v e] at b
  have zero : (lam-t)*form B e v=0 := by linarith only [a,b]
  have perpendicular := (mul_eq_zero.mp zero).resolve_left (sub_ne_zero.mpr ne)
  have impossible:=apart e perpendicular
  rw [eigen_pairing A B e ee e,unit,mul_one,mul_one] at impossible
  exact low.not_ge impossible

theorem least_certified_mode {n : ℕ} (C : SpectralReplay.Mat) (A B : M (Fin n)) (sa : symm A) (sb : symm B)
    (coercive : ∀ x : V (Fin n),∀ i,(x i)^2≤form B x x) (α : ℝ) (sq : Square C n)
    (data : ∀ i j : Fin n,Encloses (SpectralReplay.atM C i.val j.val) (pencil A B α i j))
    (ok : SpectralReplay.oneNegative C=true) (e : V (Fin n)) (lam : ℝ) (unit : form B e e=1)
    (low : lam<α) (eig : ∀ i,row A e i=lam*row B e i) :
    PSD (pencil A B lam) := by
  obtain ⟨clock,rows⟩:=sq
  subst n
  obtain ⟨v,t,_,_,ev,apart⟩:=machine_mode C A B sa sb coercive α ⟨rfl,rows⟩ data ok
  have id:=same_low_value A B sa sb v e unit ev eig low apart
  obtain ⟨m,s,mu,em,minimum⟩:=generalized_minimum A B sa sb coercive ⟨e,unit ▸ zero_lt_one⟩
  have le:=minimum e
  rw [pencil_form,eigen_pairing A B e eig e,unit,mul_one,mul_one] at le
  have meq:=same_low_value A B sa sb v m mu ev em (lt_of_le_of_lt (by linarith only [le] : s≤lam) low) apart
  rwa [id,←meq]

end
end SparseHalfSuite.ReplayBounds
#print axioms SparseHalfSuite.ReplayBounds.same_low_value
#print axioms SparseHalfSuite.ReplayBounds.least_certified_mode

