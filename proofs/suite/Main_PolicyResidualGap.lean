import Main_PolicyOrthogonal
open Finset R3Spectral
namespace SparseHalfSuite.ReplayBounds
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]

theorem mass_cauchy (B : M I) (sb : symm B) (ps : PSD B) (u F : V I) (up : 0<form B u u) :
    (form B u F)^2≤form B u u*form B F F := by
  let a:=form B u u
  let b:=form B u F
  have cmp:=ps (fun i=>a*F i+(-b)*u i)
  rw [form_combination B sb,form_symm sb F u] at cmp
  change 0≤a^2*form B F F+2*a*(-b)*b+(-b)^2*a at cmp
  have h : 0≤a*(a*form B F F-b^2) := by nlinarith only [cmp]
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right h up)

/-- The residual estimate works directly on the codimension-one complement.
No choice of an orthonormal eigenbasis occurs in its hypotheses. -/
theorem residual_to_projection (A B : M I) (sb : symm B) (ps : PSD B)
    (v : V I) {ev α t : ℝ} (unit : form B v v=1) (eig : ∀ i,row A v i=ev*row B v i)
    (sep : ∀ y,form B y v=0 → α*form B y y≤form A y y) (gap : t<α)
    (x F : V I) (res : ∀ y,form B y F=form A y x-t*form B y x) :
    let a:=form B x v
    let y:=fun i=>x i-a*v i
    (α-t)^2*form B y y≤form B F F := by
  intro a y
  have desc : y=(fun i=>1*x i+(-a)*v i) := by funext i;dsimp [y];ring
  have orth : form B y v=0 := by rw [desc,form_add_left,unit];dsimp [a];ring
  have eva : form A y v=0 := by rw [eigen_pairing _ _ _ eig,orth,mul_zero]
  have projB : form B y y=form B y x := by rw [desc,form_add_right];rw [←desc,orth];ring
  have projA : form A y y=form A y x := by rw [desc,form_add_right];rw [←desc,eva];ring
  have pay : (α-t)*form B y y≤form B y F := by rw [res,←projB,←projA];linarith only [sep y orth]
  rcases eq_or_lt_of_le (ps y) with zero|positive
  · rw [←zero,mul_zero];exact ps F
  · have l0:=mul_nonneg (sub_nonneg.mpr gap.le) positive.le
    have bill:=mul_self_le_mul_self l0 pay
    have cmp:=mass_cauchy B sb ps y F positive
    apply (le_of_mul_le_mul_right _ positive)
    nlinarith only [bill,cmp]

end
end SparseHalfSuite.ReplayBounds
#print axioms SparseHalfSuite.ReplayBounds.mass_cauchy
#print axioms SparseHalfSuite.ReplayBounds.residual_to_projection

