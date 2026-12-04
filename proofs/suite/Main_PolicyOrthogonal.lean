import Main_PolicyRayleigh
open Finset R3Spectral
namespace SparseHalfSuite.ReplayBounds
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]

omit [DecidableEq I] in
theorem eigen_pairing (A B : M I) (v : V I) {ev : ℝ} (eig : ∀ i,row A v i=ev*row B v i) (x : V I) :
    form A x v=ev*form B x v := by
  unfold form;simp only [eig,mul_sum]
  apply sum_congr rfl;intro i _;ring

theorem form_combination (A : M I) (sa : symm A) (u v : V I) (s t : ℝ) :
    form A (fun i=>s*u i+t*v i) (fun i=>s*u i+t*v i)=s^2*form A u u+2*s*t*form A u v+t^2*form A v v := by
  rw [form_add_left,form_add_right,form_add_right,form_symm sa v u];ring

/-- A separating pivot computation leaves a single direction below the threshold.
On the mass-orthogonal complement of a minimizing eigenvector the form is at
least the separator times the mass form. -/
theorem mass_gap (A B : M I) (sa : symm A) (sb : symm B) {α : ℝ} (v : V I) {ev : ℝ}
    (unit : form B v v=1) (eig : ∀ i,row A v i=ev*row B v i) (low : ev<α)
    (l : V I→ₗ[ℝ]ℝ) (kernel : ∀ x,l x=0 → x≠0 → 0<form (pencil A B α) x x)
    (x : V I) (orth : form B x v=0) : α*form B x x≤form A x x := by
  let Q:=pencil A B α
  have sym : symm Q := fun i j=>by unfold Q pencil;rw [sa i j,sb i j]
  have zero : form Q (0 : V I) 0=0 := by simp [form]
  have vn : v≠0 := by intro h;rw [h] at unit;simp [form] at unit
  have energy : form Q v v=ev-α := by rw [pencil_form,eigen_pairing _ _ _ eig,unit];ring
  have lv : l v≠0 := by intro hz;have pos:=kernel v hz vn;change 0<form Q v v at pos;rw [energy] at pos;linarith
  let z:=l v • x-l x • v
  have kz : l z=0 := by simp [z,mul_comm]
  have pos : 0≤form Q z z := by
    by_cases hz : z=0
    · rw [hz,zero]
    · exact (kernel z kz hz).le
  have coord : z=(fun i=>l v*x i+(-(l x))*v i) := by funext i;change l v*x i-l x*v i=l v*x i+(-(l x))*v i;ring
  have cross : form Q x v=0 := by rw [pencil_form,eigen_pairing _ _ _ eig,orth];ring
  rw [coord,form_combination Q sym,cross,energy] at pos
  have side:=mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (-(l x))) (sub_nonpos.mpr low.le)
  have bound : 0≤(l v)^2*form Q x x := by linarith only [pos,side]
  have sign : 0≤form Q x x := nonneg_of_mul_nonneg_right bound (sq_pos_of_ne_zero lv)
  change 0≤form (pencil A B α) x x at sign
  rw [pencil_form] at sign;exact sub_nonneg.mp sign

theorem select_mode (A B : M I) (sa : symm A) (sb : symm B)
    (coercive : ∀ x : V I,∀ i,(x i)^2≤form B x x)
    (α : ℝ) (l : V I→ₗ[ℝ]ℝ) (negative : ∃ x,form (pencil A B α) x x<0)
    (kernel : ∀ x,l x=0 → x≠0 → 0<form (pencil A B α) x x) :
    ∃ (v : V I) (ev : ℝ),form B v v=1 ∧ ev<α ∧ (∀ i,row A v i=ev*row B v i) ∧
      ∀ x : V I,form B x v=0 → α*form B x x≤form A x x := by
  obtain ⟨x,neg⟩:=negative
  have xn : x≠0 := by intro h;rw [h] at neg;simp [form] at neg
  obtain ⟨k,hk⟩ : ∃ i,x i≠0 := by by_contra! h;exact xn (funext h)
  have pos:=(sq_pos_of_ne_zero hk).trans_le (coercive x k)
  obtain ⟨v,t,unit,eig,psd⟩:=generalized_minimum A B sa sb coercive ⟨x,pos⟩
  have lower:=psd x;rw [pencil_form] at lower neg
  have below : t<α := by
    by_contra! no
    have bill:=mul_le_mul_of_nonneg_right no pos.le
    linarith only [bill,lower,neg]
  exact ⟨v,t,unit,below,eig,mass_gap A B sa sb v unit eig below l kernel⟩
end
end SparseHalfSuite.ReplayBounds
#print axioms SparseHalfSuite.ReplayBounds.eigen_pairing
#print axioms SparseHalfSuite.ReplayBounds.form_combination
#print axioms SparseHalfSuite.ReplayBounds.mass_gap
#print axioms SparseHalfSuite.ReplayBounds.select_mode

