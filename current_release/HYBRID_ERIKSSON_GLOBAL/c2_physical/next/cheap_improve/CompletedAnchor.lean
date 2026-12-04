import Main_SiteConstraints
open Finset R3Spectral
namespace CheapDiscount
open SparseHalfSuite SparseHalfSuite.Cuts

theorem completed_algebra {p q μ e z total c d T : ℝ} (pq:p=1-q) (pp:0<p) (qp:0<q)
    (low : d≤q → e≤μ-4*T*(1-d)^2 ∧ q*c≤exteriorBill μ e z total 1 ((q-d)/(1-d)))
    (high : q≤d → q*c*d≤q*z) :
    c*d+max 0 (q-d)/p*(c-total-μ+p*4*T*(1-d))≤z := by
  by_cases sm:d≤q
  · have vp:0<1-d := by linarith
    have bill : (1-d)^2*exteriorBill μ e z total 1 ((q-d)/(1-d))=
        (q-d)^2*μ+(q-d)*p*e+p*(1-d)*z+(q-d)*(1-d)*total := by
      rw [pq];unfold exteriorBill priceBill
      field_simp [vp.ne'];ring
    obtain ⟨le,lp⟩:=low sm
    have paid:=mul_le_mul_of_nonneg_left lp (sq_nonneg (1-d))
    rw [bill] at paid
    have extra:=mul_le_mul_of_nonneg_left le (mul_nonneg (sub_nonneg.mpr sm) pp.le)
    rw [max_eq_right (sub_nonneg.mpr sm)]
    have core : p*(c*d)+(q-d)*(c-total-μ+p*4*T*(1-d))≤p*z := by
      apply le_of_mul_le_mul_left (a:=1-d) _ vp
      rw [pq] at paid extra ⊢
      nlinarith only [paid,extra]
    apply (mul_le_mul_left pp).mp
    convert core using 1
    field_simp
    ring
  · rw [max_eq_left (sub_nonpos.mpr (le_of_not_ge sm)),zero_div,zero_mul,add_zero]
    apply (mul_le_mul_left qp).mp
    simpa only [mul_assoc] using high (le_of_not_ge sm)

variable {I : Type} [Fintype I] [DecidableEq I]
/-- The completed anchor is the actual complementary half on a physical neighborhood and its residual. -/
theorem physical_completed_anchor (A : M I) (tf : R4Sphere.TF A) (X ν : V I)
    (x0 : ∀ i,0≤X i) (law : capacities ν) {y T : ℝ} (yp : 1/2<y)
    (mass : ∑ i,X i=1-y) (bad : T≤beta A (fun i=>X i+y*ν i)) (v:I) :
    let n:=neighborMass A ν v
    let d:=∑ i,n i
    let p:=1/(2*y)
    let q:=1-p
    let c:=((T-energy A X)/y^2)/q
    c*d+max 0 (q-d)/p*(c-form A ν X/y-energy A ν+p*4*T*(1-d))≤form A n X/y := by
  intro n d p q c
  have yp' : 0<2*y := by linarith
  have pp:0<p := by dsimp [p];positivity
  have qp:0<q := by
    dsimp [q,p];have := (div_lt_one yp').mpr (show 1<2*y by linarith);linarith
  have id : q*c=(T-energy A X)/y^2 := by dsimp only [c];field_simp;ring
  have h:=physical_site A tf X ν x0 law yp mass bad v
  apply completed_algebra (e:=form A n ν) (pq:=by dsimp only [q];ring) pp qp
  · intro l;rw [id];exact h.1 l
  · intro l;rw [id];exact (h.2 l).2

end CheapDiscount
#print axioms CheapDiscount.physical_completed_anchor


