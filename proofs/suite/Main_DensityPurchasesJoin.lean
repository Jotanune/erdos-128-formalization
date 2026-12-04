import Main_DensityMatching
open Finset R3Spectral
namespace SparseHalfSuite.DensityWindow
open Cuts CubicLaw PentagonGluing
noncomputable section
variable {I : Type} [Fintype I]

theorem fixed_quota (A : M I) (sy : symm A) {w : V I} (hw : capacities w) (z a : V I)
    {k t C : ℝ} (k0 : 0≤k) (z0 : ∀ i,0≤z i) (room : ∀ i,z i+k*a i≤w i)
    (mass : (∑ i,z i)+k*t=1/2) (quote : QuotaBound A a t C) :
    beta A w≤energy A z+k*t*form A z a+k^2*C := by
  classical
  obtain ⟨Ω,fin,π,g,⟨prob,ok,center⟩,bill⟩:=quote
  letI : Fintype Ω:=fin
  let f (s : Ω) i:=z i+k*g s i
  have bound (s : Ω) (pos : 0<π s) : beta A w≤energy A (f s) := by
    obtain ⟨box,mm⟩:=ok s pos
    apply beta_le hw
    refine ⟨fun i=>⟨add_nonneg (z0 i) (mul_nonneg k0 (box i).1),?_⟩,?_⟩
    · exact (add_le_add_left (mul_le_mul_of_nonneg_left (box i).2 k0) _).trans (room i)
    · simpa only [f,sum_add_distrib,←mul_sum,mm] using mass
  have lower : beta A w≤average π (fun s=>energy A (f s)) := by
    change beta A w≤∑ s,π s*energy A (f s)
    calc
      _ = ∑ s,π s*beta A w:=by rw [←sum_mul,prob.2,one_mul]
      _ ≤ _:=sum_le_sum (fun s _=>by
        rcases (prob.1 s).eq_or_lt with h|h
        · simp [←h]
        · exact mul_le_mul_of_nonneg_left (bound s h) h.le)
  have ex (s : Ω) : energy A (f s)=energy A z+k^2*energy A (g s)+k*form A z (g s) := by
    simpa [f,energy] using R4Rounding.splitCost A sy z (g s) 1 k
  have av : average π (fun s=>form A z (g s))=t*form A z a := by
    rw [right_average];simp_rw [center]
    unfold form row
    simp_rw [mul_left_comm _ t,←mul_sum]
    rw [mul_sum];apply sum_congr rfl;intro i _;ring
  simp_rw [ex] at lower
  change beta A w≤average π (((fun _=>energy A z)+(fun s=>k^2*energy A (g s)))+(fun s=>k*form A z (g s))) at lower
  rw [map_add,map_add,avg_constant π prob,avg_scale,avg_scale,av] at lower
  nlinarith only [lower,mul_le_mul_of_nonneg_left bill (sq_nonneg k)]

end
end SparseHalfSuite.DensityWindow
#print axioms SparseHalfSuite.DensityWindow.fixed_quota
