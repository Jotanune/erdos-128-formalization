import Main_DensityFusionMerge
import Main_DensityFusionPeel
import Main_DensityPartitionLimit

open Finset Filter Topology R3Spectral
namespace SparseHalfSuite.CubicLaw
open Cuts
noncomputable section
variable {I : Type} [Fintype I]

def fusionCoefficient (n : ℕ) : ℝ := 2/5+(1/10)*(1/6)^n

/-- After n refinements of the stopping configuration every mass kt admits
k equal pieces with total internal cost at most the nth coefficient times t². -/
theorem packing_refinements (A : M I) (tf : R4Sphere.TF A) (n k : ℕ) (kp : 0<k)
    (a : V I) {t : ℝ} (tp : 0<t) (nn : ∀ i,0≤a i) (mass : (∑ i,a i)=k*t) :
    Packing A a k t (fusionCoefficient n*t^2) := by
  induction n generalizing k a t with
  | zero =>
    rw [show fusionCoefficient 0=1/2 by norm_num [fusionCoefficient]]
    exact initial_packing A tf k kp a tp nn mass
  | succ n ih =>
    have pos : 0≤(1/6:ℝ)^n := by positivity
    have top : (1/6:ℝ)^n≤1 := pow_le_one₀ (by norm_num) (by norm_num)
    have step : fusionCoefficient (n+1)=1/3+fusionCoefficient n/6 := by
      unfold fusionCoefficient;rw [pow_succ];ring
    apply peel_to_degree A tf tp (by unfold fusionCoefficient;nlinarith only [pow_nonneg (by norm_num : (0:ℝ)≤1/6) (n+1)]) _ k kp a nn mass
    intro m hm b b0 mb hJ
    rw [step]
    apply merge_packing A tf.symmetry b hm (by unfold fusionCoefficient;nlinarith only [top]) hJ
    apply ih (2*m) (by omega) b (show 0<t/2 by positivity) b0
    rw [mb];push_cast;ring

/-- Compactness of the tuple of allocations attains the limiting coefficient.
This applies to any real weight vector, including boundary points. -/
theorem two_fifths_partition (A : M I) (tf : R4Sphere.TF A) (a : V I) (law : capacities a)
    (k : ℕ) (kp : 0<k) : Parts A a k ((2/5)/(k:ℝ)^2) := by
  have K : 0<(k:ℝ) := by exact_mod_cast kp
  let t : ℝ := 1/k
  have tp : 0<t := by dsimp [t];positivity
  have mass : (∑ i,a i)=k*t := by rw [law.2];dsimp [t];field_simp
  have dec : Tendsto (fun n : ℕ=>(1/6:ℝ)^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have limit : Tendsto fusionCoefficient atTop (𝓝 (2/5)) := by
    unfold fusionCoefficient
    simpa only [mul_zero,add_zero] using
      (tendsto_const_nhds (x:=(2/5:ℝ)) (f:=atTop (α:=ℕ))).add
        ((tendsto_const_nhds (x:=(1/10:ℝ))).mul dec)
  have cost : (2/5:ℝ)*t^2=(2/5)/(k:ℝ)^2 := by dsimp [t];ring
  apply parts_limit_with_budgets A a (fun _=>a) (fun _=>law) tendsto_const_nhds
    (fun n=>fusionCoefficient n*t^2)
  · rw [←cost];exact limit.mul tendsto_const_nhds
  · intro n
    exact packing_refinements A tf n k kp a tp law.1 mass

theorem twelfth_parts (A : M I) (tf : R4Sphere.TF A) (a : V I) (law : capacities a) :
    Parts A a 12 (1/360) := by
  convert two_fifths_partition A tf a law 12 (by decide) using 1;norm_num

end
end SparseHalfSuite.CubicLaw
#print axioms SparseHalfSuite.CubicLaw.packing_refinements
#print axioms SparseHalfSuite.CubicLaw.two_fifths_partition
#print axioms SparseHalfSuite.CubicLaw.twelfth_parts
