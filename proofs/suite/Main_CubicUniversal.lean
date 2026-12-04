import Main_CubicStopped
import Main_CubicPeeling
open Finset R3Spectral
namespace SparseHalfSuite.CubicLaw
open Cuts
noncomputable section
variable {I : Type} [Fintype I]

/-- Every quota is realised by a centred finite law. The only external facts
are ordinary unweighted balanced partition theorems for halves and thirds. -/
theorem centered_cubic (A : M I) (tf : R4Sphere.TF A) (bisection : DiscreteParts 2 (1/16))
    (trisection : DiscreteParts 3 (1/36)) (a : V I) (law : capacities a)
    (q : ℝ) (low : 0≤q) (top : q≤1) : QuotaBound A a q (163/500*q^3) := by
  classical
  rcases low.eq_or_lt with z|qp
  · subst q;simpa using proportional_quota A a law (le_refl (0:ℝ)) (by norm_num : (0:ℝ)≤1)
  induction depth : ⌊1/q⌋₊ using Nat.strong_induction_on generalizing a q with
  | h n ih =>
    by_cases stop : q<1/2 → ∀ i,0<a i → row A a i≤q
    · exact stopped_quota A tf a law bisection trisection qp top stop
    push_neg at stop
    obtain ⟨small,u,_,heavy⟩ := stop
    let m := 1-q
    let d := row A a u
    let B i := (q/d)*neighborMass A a u i
    let v i := (a i-B i)/m
    have mp : 0<m := by dsimp [m];linarith
    have dp : 0<d := qp.trans heavy
    have rat : 0≤q/d ∧ q/d≤1 := ⟨div_nonneg qp.le dp.le,(div_le_one dp).mpr heavy.le⟩
    have box i : 0≤B i ∧ B i≤a i := by
      have seed : 0≤neighborMass A a u i ∧ neighborMass A a u i≤a i := by
        rcases tf.entries u i with z|z <;> simp [neighborMass,z,law.1 i]
      exact ⟨mul_nonneg rat.1 seed.1,(mul_le_of_le_one_left seed.1 rat.2).trans seed.2⟩
    have sumB : (∑ i,B i)=q := by dsimp only [B];rw [←mul_sum];exact div_mul_cancel₀ _ dp.ne'
    have v0 i : 0≤v i := div_nonneg (sub_nonneg.mpr (box i).2) mp.le
    have vlaw : capacities v := ⟨v0,by simp only [v,div_eq_mul_inv,←sum_mul,sum_sub_distrib,law.2,sumB];exact mul_inv_cancel₀ mp.ne'⟩
    have free : energy A B=0 := by
      have eq : energy A B=(q/d)^2*energy A (neighborMass A a u) := R4Rounding.costScale A _ _
      rw [eq,neighbor_zero A tf,mul_zero]
    have tp : 0<q/m := div_pos qp mp
    have chi : q/m≤1 := (div_le_one mp).mpr (by dsimp [m];linarith)
    have recip : 1/q=1/(q/m)+1 := by dsimp [m];field_simp
    have dec : ⌊1/(q/m)⌋₊<n := by
      rw [←depth,recip,Nat.floor_add_one (by positivity : 0≤1/(q/m))];omega
    have next : QuotaBound A v (q/m) (163/500*(q/m)^3) := ih _ dec v vlaw (q/m) tp.le chi tp rfl
    apply reinsert A a B v qp mp (by dsimp [m];ring) (fun i=>(box i).1) v0 _ sumB free next
    intro i;dsimp [v];field_simp
end
end SparseHalfSuite.CubicLaw
#print axioms SparseHalfSuite.CubicLaw.centered_cubic
