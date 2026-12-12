import Main_PairedProfiles
open Finset R3Spectral
namespace SparseHalfSuite.Cuts
noncomputable section

/-- The two relevant endpoints of the paired purchase. At d=q either
description is valid, including the common cutoff face of two boxes. -/
theorem purchase_endpoints {p q k μ e z total price d : ℝ} (p0 : 0<p) (q0 : 0<q)
    (pq : p+q=1)
    (test : ∀ a b : ℝ,0≤a → a≤1 → 0≤b → b≤1 → a*d+b*(1-d)=p →
      k*p^2≤priceBill μ e a b ∧ price≤exteriorBill μ e z total (1-a) (1-b)) :
    (d≤q → e≤μ-k*(1-d)^2 ∧ price≤exteriorBill μ e z total 1 ((q-d)/(1-d))) ∧
    (q≤d → e≤d*(μ-k*p^2)/q ∧ price*d≤q*z) := by
  constructor
  · intro low
    have pos : 0<1-d := by linarith
    have b1 : p/(1-d)≤1 := (div_le_one pos).mpr (by linarith)
    obtain ⟨pure,priced⟩ := test 0 (p/(1-d)) le_rfl (by norm_num) (div_nonneg p0.le pos.le) b1
      (by rw [div_mul_cancel₀ _ pos.ne'];ring)
    have pure' : k*p^2≤(p^2/(1-d)^2)*(μ-e) := by simpa [priceBill,div_pow] using pure
    have paid : k*(1-d)^2≤μ-e := by
      apply le_of_mul_le_mul_left (a:=p^2) _ (sq_pos_of_pos p0)
      have tmp := mul_le_mul_of_nonneg_right pure' (sq_nonneg (1-d))
      have cancel : p^2/(1-d)^2*(μ-e)*(1-d)^2=p^2*(μ-e) := by field_simp
      rw [cancel] at tmp;linarith
    have rest : 1-p/(1-d)=(q-d)/(1-d) := by field_simp;linarith
    rw [sub_zero,rest] at priced
    exact ⟨by linarith,priced⟩
  · intro high
    have dp := q0.trans_le high
    have paid := div_mul_cancel₀ q dp.ne'
    have inside : q/d≤1 := (div_le_one dp).mpr high
    obtain ⟨pure,priced⟩ := test (1-q/d) 1 (by linarith) (by linarith [div_nonneg q0.le dp.le])
      zero_le_one le_rfl (by linarith only [paid,pq])
    have pe : k*p^2≤μ-q/d*e := by apply pure.trans_eq;unfold priceBill;ring
    have pe' := mul_le_mul_of_nonneg_right pe dp.le
    have identity : (μ-q/d*e)*d=μ*d-q*e := by field_simp
    rw [identity] at pe'
    have cost : price≤q/d*z := by simpa [exteriorBill,priceBill] using priced
    have c := mul_le_mul_of_nonneg_right cost dp.le
    have c' : (q/d*z)*d=q*z := by field_simp
    rw [c'] at c
    exact ⟨(le_div_iff₀ q0).mpr (by linarith only [pe']),c⟩

theorem physical_site {I : Type} [Fintype I] [DecidableEq I] (A : M I) (tf : R4Sphere.TF A)
    (X ν : V I) (x0 : ∀ i,0≤X i) (law : capacities ν) {y T : ℝ} (yp : 1/2<y)
    (mass : ∑ i,X i=1-y) (bad : T≤beta A (fun i=>X i+y*ν i)) (v : I) :
    let n := neighborMass A ν v
    let d := ∑ i,n i
    let p := 1/(2*y)
    let q := 1-p
    let μ := energy A ν
    let e := form A n ν
    let z := form A n X/y
    let total := form A ν X/y
    let price := (T-energy A X)/y^2
    (d≤q → e≤μ-4*T*(1-d)^2 ∧ price≤exteriorBill μ e z total 1 ((q-d)/(1-d))) ∧
    (q≤d → e≤d*(μ-4*T*p^2)/q ∧ price*d≤q*z) := by
  have y0 : 0<y := by linarith
  have p0 : 0<1/(2*y) := by positivity
  have q0 : 0<1-1/(2*y) := by have := (div_lt_one (show 0<2*y by linarith)).mpr (show 1<2*y by linarith);linarith
  have paid : 4*T*(1/(2*y))^2=T/y^2 := by field_simp;ring
  dsimp only
  apply purchase_endpoints p0 q0 (by ring)
  intro a b a0 a1 b0 b1 quota
  rw [paid]
  exact paired_profiles A tf X ν x0 law y0 mass bad v a b a0 a1 b0 b1 quota
end
end SparseHalfSuite.Cuts
#print axioms SparseHalfSuite.Cuts.purchase_endpoints
#print axioms SparseHalfSuite.Cuts.physical_site
