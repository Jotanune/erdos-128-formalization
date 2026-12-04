import Main_PolicyLeastMode
open Finset R3Spectral
namespace SparseHalfSuite.ReplayBounds
noncomputable section

theorem single_low_line {I : Type} [Fintype I] [DecidableEq I] (K B : M I) (v : V I) (t α : ℝ)
    (unit : form B v v=1) (low : t<α) (ev : ∀ i,row K v i=t*row B v i)
    (apart : ∀ u,form B u v=0 → α*form B u u≤form K u u)
    (co : ∀ u : V I, ∀ i,(u i)^2≤form B u u) (z : V I) (ez : ∀ i,row K z i=t*row B z i) :
    ∃ c : ℝ, ∀ i,z i=c*v i := by
  let c:=form B z v
  let u:=fun i=>1*z i+(-c)*v i
  have orth : form B u v=0 := by dsimp only [u];rw [form_add_left,unit];dsimp [c];ring
  have eq : form K u u=t*form B u u := by
    change form K u (fun i=>1*z i+(-c)*v i)=t*form B u (fun i=>1*z i+(-c)*v i)
    rw [form_add_right,form_add_right,eigen_pairing K B z ez,eigen_pairing K B v ev]
    ring
  have le:=apart u orth
  rw [eq] at le
  have h : (α-t)*form B u u≤0 := by linarith only [le]
  have zero := nonpos_of_mul_nonpos_right h (sub_pos.mpr low)
  refine ⟨c,fun i=>?_⟩
  have p := (co u i).trans zero
  have hi : u i=0 := by nlinarith only [p,sq_nonneg (u i)]
  change 1*z i+(-c)*v i=0 at hi
  linarith

theorem simple_least {n : ℕ} (C : SpectralReplay.Mat) (K B : M (Fin n)) (sk : symm K) (sb : symm B)
    (co : ∀ u : V (Fin n), ∀ i,(u i)^2≤form B u u) (α : ℝ) (sq : Square C n)
    (data : ∀ i j : Fin n,Encloses (SpectralReplay.atM C i.val j.val) (pencil K B α i j))
    (ok : SpectralReplay.oneNegative C=true) (e : V (Fin n)) (lam : ℝ) (norm : form B e e=1)
    (ps : PSD (pencil K B lam)) (eig : ∀ i,row K e i=lam*row B e i) :
    lam<α ∧ ∀ z : V (Fin n),(∀ i,row K z i=lam*row B z i) → ∃ k : ℝ, ∀ i,z i=k*e i := by
  obtain ⟨clock,rows⟩:=sq
  subst n
  obtain ⟨v,t,unit,low,ev,apart⟩:=machine_mode C K B sk sb co α ⟨rfl,rows⟩ data ok
  have h:=ps v
  rw [pencil_form,eigen_pairing K B v ev,unit,mul_one,mul_one] at h
  have lowe : lam<α := lt_of_le_of_lt (by linarith only [h] : lam≤t) low
  have equality:=same_low_value K B sk sb v e norm ev eig lowe apart
  subst t
  obtain ⟨a,ae⟩:=single_low_line K B v lam α unit low ev apart co e eig
  have anz : a≠0 := by
    intro z;have ee : e=0 := funext (fun i=>by simpa [z] using ae i)
    simp [ee,form,row] at norm
  refine ⟨lowe,?_⟩
  intro z ez
  obtain ⟨c,zc⟩:=single_low_line K B v lam α unit low ev apart co z ez
  refine ⟨c/a,fun i=>?_⟩
  rw [zc i,ae i];field_simp;ring

end
end SparseHalfSuite.ReplayBounds
#print axioms SparseHalfSuite.ReplayBounds.single_low_line
#print axioms SparseHalfSuite.ReplayBounds.simple_least
