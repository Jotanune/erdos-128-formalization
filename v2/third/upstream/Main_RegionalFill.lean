import HalfStability
open Finset R3Spectral
namespace SparseHalfSuite.TraceCut
noncomputable section
variable {I : Type} [Fintype I] {A : M I} {w : V I}

/-- Increasing a subprofile of the capacities charges at most the maximum degree per unit bought. -/
theorem purchase (sy : symm A) (nn : ∀ i j, 0 ≤ A i j) {d : ℝ} (degree : ∀ i, row A w i ≤ d)
    {p q : V I} (up : ∀ i, p i ≤ q i) (cap : ∀ i, q i ≤ w i) :
    energy A q - energy A p ≤ d * ((∑ i,q i) - ∑ i,p i) := by
  classical
  let t (i : I) := q i - p i
  have bound (g : V I) (le : ∀ i, g i ≤ w i) : form A t g ≤ (∑ i,t i)*d := by
    unfold form
    rw [sum_mul]
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ((row_mono nn le i).trans (degree i))
      (sub_nonneg.mpr (up i))
  have sub (g : V I) : form A t g = form A q g - form A p g := by
    simpa [t,sub_eq_add_neg] using form_add_left A q p g 1 (-1)
  have b := bound q cap
  have c := bound p (fun i => (up i).trans (cap i))
  rw [sub,form_symm sy p q] at b
  rw [sub] at c
  simp only [t,sum_sub_distrib] at b c
  unfold energy R4Rounding.cost
  linarith only [b,c]

/-- Fill or thin a section in the original weighted graph, including both boundary cases. -/
theorem round_section (sy : symm A) (nn : ∀ i j, 0 ≤ A i j) (hw : capacities w) {d : ℝ}
    (degree : ∀ i, row A w i ≤ d) (p : V I) (p0 : ∀ i,0 ≤ p i) (pw : ∀ i,p i ≤ w i) :
    beta A w ≤ energy A p + d * max 0 (1/2 - ∑ i,p i) := by
  let s := ∑ i,p i
  by_cases small : s < 1/2
  · let k := (1/2-s)/(1-s)
    have den : 0 < 1-s := by linarith
    have k0 : 0 ≤ k := div_nonneg (by linarith) den.le
    have k1 : k ≤ 1 := (div_le_one den).mpr (by linarith)
    let q (i : I) := p i+k*(w i-p i)
    have up i : p i ≤ q i := le_add_of_nonneg_right (mul_nonneg k0 (sub_nonneg.mpr (pw i)))
    have cap i : q i ≤ w i := by
      have := mul_le_of_le_one_left (sub_nonneg.mpr (pw i)) k1
      dsimp [q];linarith
    have quota : ∑ i,q i = 1/2 := by
      simp only [q,sum_add_distrib,←mul_sum,sum_sub_distrib,hw.2]
      change s+k*(1-s)=1/2
      rw [show k*(1-s)=1/2-s from div_mul_cancel₀ _ den.ne'];ring
    have h := beta_le (A:=A) hw (show q ∈ halves w from
      ⟨fun i=>⟨(p0 i).trans (up i),cap i⟩,quota⟩)
    have pay := purchase sy nn degree up cap
    rw [quota] at pay
    rw [max_eq_right (show 0 ≤ 1/2-∑ i,p i by change 0 ≤ 1/2-s;linarith)]
    linarith only [pay,h]
  · have half : 1/2 ≤ s := le_of_not_gt small
    have pos : 0 < s := by linarith
    let k := (1/2)/s
    have k0 : 0 ≤ k := div_nonneg (by norm_num) pos.le
    have k1 : k ≤ 1 := (div_le_one pos).mpr half
    let q (i : I) := k*p i
    have q0 i : 0 ≤ q i := mul_nonneg k0 (p0 i)
    have qp i : q i ≤ p i := mul_le_of_le_one_left (p0 i) k1
    have quota : ∑ i,q i = 1/2 := by
      rw [show (∑ i,q i)=k*s from (mul_sum ..).symm]
      exact div_mul_cancel₀ _ pos.ne'
    have h := beta_le (A:=A) hw (show q ∈ halves w from ⟨fun i=>⟨q0 i,(qp i).trans (pw i)⟩,quota⟩)
    rw [max_eq_left (show 1/2-∑ i,p i ≤ 0 by change 1/2-s ≤ 0;linarith),mul_zero,add_zero]
    exact h.trans (energy_mono nn q0 qp)
end
end SparseHalfSuite.TraceCut
#print axioms SparseHalfSuite.TraceCut.purchase
#print axioms SparseHalfSuite.TraceCut.round_section

