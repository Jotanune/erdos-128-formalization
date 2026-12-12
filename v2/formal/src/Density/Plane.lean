import Density.Atom

/-! The adaptive multiplier uses the independent product of the two occupation scores. No denominator is introduced when both means vanish. -/
namespace L128.Density
open Erdos128 Finset L128.Colours L128.Flags
open scoped Classical
noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V}
  {A : V → V → ℝ} {w f g P U : V → ℝ}


theorem envelope {b c d h : ℝ} (hd : max d 0 ≤ h)
    (test : ∀ t : ℝ, -1 ≤ t → t ≤ 1 → 0 ≤ b+t*c+t^2*d) (q p r : ℝ) :
    0 ≤ b*(q*q+p*p) + c*(q*p+p*q) + h*(4*(r^2*(q*q)+(1-r)^2*(p*p))) := by
  by_cases e : q*q+p*p=0
  · have eq : q=0 := by nlinarith [sq_nonneg p]
    have ep : p=0 := by nlinarith [sq_nonneg q]
    simp [eq,ep]
  have hs : 0 < q*q+p*p := lt_of_le_of_ne (add_nonneg (mul_self_nonneg q)
    (mul_self_nonneg p)) (Ne.symm e)
  let t:=2*q*p/(q*q+p*p)
  have hlo : -1 ≤ t := (le_div_iff₀ hs).mpr (by nlinarith [sq_nonneg (q+p)])
  have hhi : t ≤ 1 := (div_le_iff₀ hs).mpr (by nlinarith [sq_nonneg (q-p)])
  have htest := (test t hlo hhi).trans
    (add_le_add_left (mul_le_mul_of_nonneg_left ((le_max_left _ _).trans hd) (sq_nonneg t)) _)
  apply nonneg_of_mul_nonneg_left _ hs
  calc
    0 ≤ (b+t*c+t^2*h)*(q*q+p*p)^2 + (4*h)*(r*(q*q+p*p)-p*p)^2 :=
      add_nonneg (mul_nonneg htest (sq_nonneg _)) (mul_nonneg
        (mul_nonneg (by norm_num) ((le_max_right _ _).trans hd)) (sq_nonneg _))
    _ = _ := by
      unfold t
      field_simp
      ring

theorem admissible {x v t : ℝ} (h : |x|+|v| ≤ 1) (l : -1 ≤ t) (u : t ≤ 1) :
    -1 ≤ x+t*v ∧ x+t*v≤1 := by
  apply abs_le.mp
  refine (abs_add_le _ _).trans (le_trans ?_ h)
  rw [abs_mul]
  exact add_le_add_left (mul_le_of_le_one_left (abs_nonneg v) (abs_le.mpr ⟨l,u⟩)) _

theorem localize {I : Type*} [Fintype I] (m : I → ℝ)
    (B C H q p qp : I → ℝ) (r : ℝ)
    (h : 0 ≤ lawMean m B*(lawMean m q+lawMean m p) +
      lawMean m C*(lawMean m qp) +
      lawMean m H*(4*(r^2*lawMean m q+(1-r)^2*lawMean m p))) :
    0 ≤ lawMean (productLaw m m) (fun z=>
      B z.1*(q z.2+p z.2)+C z.1*qp z.2+H z.1*(4*(r^2*q z.2+(1-r)^2*p z.2))) := by
  simp only [lawMean_add, independent m m B (fun i=>q i+p i), independent m m C qp,
    independent m m H (fun i=>4*(r^2*q i+(1-r)^2*p i)),lawMean_smul]
  exact h

end
end L128.Density
#print axioms L128.Density.envelope
#print axioms L128.Density.admissible
#print axioms L128.Density.localize
